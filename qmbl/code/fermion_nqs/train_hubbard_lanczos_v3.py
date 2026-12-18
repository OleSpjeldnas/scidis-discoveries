"""Train Stage A, fit Lanczos polynomials and measure on independent chains."""

import argparse
import json
import sys
import time
from pathlib import Path

import flax.serialization as fs
import jax

jax.config.update("jax_enable_x64", True)
import jax.numpy as jnp
import models_hubbard_lanczos_v3 as v3
import models_v2
import netket as nk
import numpy as np
import optax


def train(args, system, model):
    from qrec_verify import score

    vs = nk.vqs.MCState(
        sampler=score.fermion_sampler(system, n_chains=args.chains),
        model=model,
        n_samples=args.samples,
        n_discard_per_chain=1,
        chunk_size=args.chunk,
        seed=args.seed,
        sampler_seed=args.seed + 1,
    )
    if args.resume:
        vs.variables = fs.from_bytes(vs.variables, args.resume.read_bytes())
    if args.steps:
        driver = nk.driver.VMC_SR(
            hamiltonian=system.hamiltonian,
            variational_state=vs,
            optimizer=optax.sgd(
                optax.cosine_decay_schedule(0.04, args.steps, alpha=0.08)
            ),
            diag_shift=lambda i: 0.01 * 0.1 ** (i / args.steps),
            use_ntk=False,
            mode="real",
            momentum=0.8,
        )
        start = time.perf_counter()

        def callback(i, log, driver):
            if i % 10 == 0 or i == args.steps - 1:
                e = log["Energy"]
                print(
                    i,
                    float(e.mean.real) / system.n_sites,
                    float(e.variance),
                    round(time.perf_counter() - start, 2),
                    flush=True,
                )
                if not np.isfinite(e.mean):
                    raise FloatingPointError(e)
                (args.out / "stage_a.msgpack").write_bytes(fs.to_bytes(vs.variables))
            return True

        driver.run(n_iter=args.steps, callback=callback, show_progress=False)
    return vs.variables


def check_small():
    from qrec_verify import hamiltonians

    inst = json.loads(
        (
            Path(__file__).resolve().parents[1]
            / "instances/Hubbard/square_16_P_7_8.json"
        ).read_text()
    )
    system = hamiltonians.build(inst)
    h = system.hamiltonian
    x = np.array(
        system.hilbert.random_state(jax.random.key(76), size=16, dtype=jnp.int8)
    )
    shift = -11.7
    rng = np.random.default_rng(43)
    base = models_v2.build_stage_a(inst)
    par = jax.tree.map(
        lambda a: a + rng.normal(size=a.shape) * 0.13,
        base.init(jax.random.key(7), x[:1]),
    )

    def connected(rows):
        ys, hs = h.get_conn_padded(jnp.asarray(rows))
        return np.asarray(ys), np.asarray(hs).real

    y, hxy = connected(x)
    z, hyz = connected(y.reshape(-1, x.shape[-1]))
    hops = 0
    for row, edges, weights in zip(x, y, hxy):
        for other, t in zip(edges, weights):
            if t == 0 or np.array_equal(row, other):
                continue
            a, b = np.flatnonzero(other != row)
            assert a // 16 == b // 16 and t == -((-1.0) ** int(row[a + 1 : b].sum()))
            hops += 1
    assert hops
    print("verified signed hops", hops)

    apply = jax.jit(base.apply)

    def psi(rows):
        flat = rows.reshape(-1, x.shape[-1])
        return np.exp(np.asarray(apply(par, flat))).real.reshape(rows.shape[:-1])

    for node in (False, True):
        if node:
            # Pair only within a row of the torus, forcing exact nodes.
            par["params"]["f_r"] = jnp.array([2.0, 1.0, 0.2, 1.0] + [0.0] * 12)
        p0, py = psi(x), psi(y)
        p1 = (hxy * py).sum(1) - shift * p0
        p1y = (hyz * psi(z)).sum(1).reshape(py.shape) - shift * py
        reference = np.stack([p0, p1, (hxy * p1y).sum(1) - shift * p1], 1)
        for order, build in enumerate((v3.build_one_ls, v3.build_two_ls), 1):
            v = variables(par, shift, np.zeros(order))
            vals, lj = jax.jit(build(inst).apply, static_argnames=("basis",))(
                v, x, basis=True
            )
            pred = np.asarray(vals) * np.exp(np.asarray(lj[:, None]))
            ref = reference[:, : order + 1]
            error = np.linalg.norm(pred - ref, axis=0) / np.maximum(
                np.linalg.norm(ref, axis=0), 1.0e-30
            )
            print("small", order, node, error)
            assert np.all(error < 1.0e-12)


def variables(base, shift, alpha):
    return {
        "params": dict(base["params"], shift=jnp.array([shift]), alpha=jnp.array(alpha))
    }


def draw(args, inst, system, base, seed, count):
    from qrec_verify import score

    vs = nk.vqs.MCState(
        sampler=score.fermion_sampler(system, n_chains=args.chains),
        model=models_v2.build_stage_a(inst),
        n_samples=count,
        n_discard_per_chain=args.burn,
        seed=seed,
        sampler_seed=seed + 1,
    )
    vs.variables = base
    return vs.samples.reshape(-1, 2 * system.n_sites)


def moments_fn(inst, system, edges):
    """Estimate <K^0> ... <K^5> on |base|^2, assuming full base support.

    Only the fifth moment needs another K application. Sample its off-diagonal
    sum uniformly with replacement from actual verifier connections. Subtract
    lower powers as control variates, restoring their exact moment coefficients.
    No stochastic edges are used by log_psi or the verifier.
    """
    model = v3.build_two_ls(inst)

    @jax.jit
    def measure(v, x, key):
        vals, lj = model.apply(v, x, basis=True)
        d, one, two = vals.T
        r, t = one / d, two / d
        y, h = system.hamiltonian.get_conn_padded(x)
        h = h.real
        diagonal = jnp.all(y == x[:, None, :], axis=-1)
        diag = (h * diagonal).sum(1) - v["params"]["shift"][0]
        valid = (h != 0) & ~diagonal
        count = valid.sum(1)
        rank = jax.random.randint(key, (len(x), edges), 0, count[:, None])
        pick = jnp.argmax(valid.cumsum(1)[:, None, :] > rank[:, :, None], -1)
        ix = jnp.arange(len(x))[:, None], pick
        ny, ly = model.apply(v, y[ix].reshape(-1, x.shape[1]), basis=True)
        a, b = 18.0, 14.0
        residual = t - a * r - b
        ry = (ny[:, 2] - a * ny[:, 1] - b * ny[:, 0]).reshape(pick.shape)
        off = h[ix] * ry * jnp.exp(ly.reshape(pick.shape) - lj[:, None]) / d[:, None]
        kr = diag * residual + count * off.mean(1)
        m2, m3, m4 = r * r, r * t, t * t
        m5 = (
            residual * kr
            + 2 * a * m4
            + (2 * b - a * a) * m3
            - 2 * a * b * m2
            - b * b * r
        )
        return jnp.stack([jnp.ones_like(r), r, m2, m3, m4, m5], -1)

    return measure


def matrices(m, order):
    idx = np.add.outer(np.arange(order + 1), np.arange(order + 1))
    return m[..., idx], m[..., idx + 1]


def evaluate(args, inst, system, base):
    from scipy.linalg import eigh

    n = system.n_sites
    shift = args.shift
    measure = moments_fn(inst, system, args.edges)
    v = variables(base, shift, [0.0, 0.0])

    def sample(label, seed, count):
        start = time.perf_counter()
        x = draw(args, inst, system, base, seed, count)
        print(
            label,
            x.shape,
            "sampling seconds",
            round(time.perf_counter() - start, 2),
            flush=True,
        )
        pieces = []
        for i in range(0, len(x), args.chunk):
            key = jax.random.fold_in(jax.random.key(seed + 2), i)
            pieces.append(np.asarray(measure(v, x[i : i + args.chunk], key)))
        m = np.concatenate(pieces).reshape(args.chains, -1, 6).mean(1)
        if not np.isfinite(m).all():
            raise FloatingPointError("Nonfinite moments, check base support")
        np.save(args.out / (label + ".npy"), m)
        print(
            label,
            "moments",
            m.mean(0),
            "seconds",
            round(time.perf_counter() - start, 2),
            flush=True,
        )
        return m, x

    fit, _ = sample("fit", args.seed + 100, args.fit)
    coefficients = []
    for order in range(3):
        s, h = matrices(fit.mean(0), order)
        e, vectors = eigh(h, s)
        c = vectors[:, 0] / vectors[0, 0]
        coefficients.append(c)
        print("fit", order, (shift + e[0]) / n, c, flush=True)
        state = base if not order else variables(base, shift, c[1:])
        (args.out / f"ls{order}.msgpack").write_bytes(fs.to_bytes(state))
    test, x = sample("holdout", args.seed + 200, args.holdout)
    result = []
    for order, c in enumerate(coefficients):
        s, h = matrices(test, order)
        num, den = c @ h @ c, c @ s @ c
        energy = (shift + num.sum() / den.sum()) / n
        loo = (shift + (num.sum() - num) / (den.sum() - den)) / n
        error = np.sqrt(args.chains - 1) * np.std(loo)
        row = {
            "order": order,
            "energy": energy,
            "chain_jackknife": error,
            "alpha": c[1:].tolist(),
            "shift": shift,
        }
        result.append(row)
        print(row, flush=True)
    (args.out / "energy.json").write_text(json.dumps(result, indent=2))
    benchmark(inst, args.out, x)


def benchmark(inst, out, x):
    """Warm batched throughput (including dispatch and synchronization)."""
    from jax import export

    x = jnp.asarray(x[:256], dtype=jnp.float64)
    if len(x) < 256:
        raise ValueError("Need at least 256 configurations to benchmark")
    (b,) = export.symbolic_shape("b")
    spec = jax.ShapeDtypeStruct((b, x.shape[1]), x.dtype)
    results = []
    for order, builder in enumerate(
        [models_v2.build_stage_a, v3.build_one_ls, v3.build_two_ls]
    ):
        state = fs.msgpack_restore((out / f"ls{order}.msgpack").read_bytes())
        v = jax.device_put(state)
        fn = jax.jit(builder(inst).apply)
        exported = export.export(fn)(v, spec)
        errors = []
        for size in (7, 64):
            direct = fn(v, x[:size])
            actual = exported.call(v, x[:size])
            np.testing.assert_allclose(actual, direct, rtol=0.0, atol=1.0e-9)
            errors.append(float(jnp.max(jnp.abs(actual - direct))))
        ref = fn(v, x)
        flip = fn(v, jnp.roll(x, inst["n_sites"], axis=1))
        np.testing.assert_allclose(flip, ref, rtol=0.0, atol=1.0e-8)
        times = []
        for size in (64, 128, 256):
            batch = x[:size]
            fn(v, batch).block_until_ready()
            runs = []
            for _ in range(5):
                t = time.perf_counter()
                for _ in range(5):
                    fn(v, batch).block_until_ready()
                runs.append((time.perf_counter() - t) * 1000 / (5 * size))
            times.append(float(np.median(runs)))
        report = {
            "order": order,
            "device": jax.devices()[0].device_kind,
            "export_max": errors,
            "spin_flip_max": float(jnp.max(jnp.abs(ref - flip))),
            "ms_per_eval_64_128_256": times,
        }
        if inst["n_sites"] == 64:
            # Frozen verifier, v1.12. Seed 1 chunks the 201 connections
            # and denominator at 128. Seed 2 chunks at 256 with 5 samples
            # per group (819 groups plus one singleton per 4096 block).
            # Includes padding, excludes compilation, checks and host I/O.
            ms64, ms128, ms256 = times
            first = (131072 + 256 * 64) * 64 * ms64 + 131072 * 202 * ms128
            second = (131072 + 256 * 128) * 64 * ms128 + 32 * (
                819 * 5 + 2
            ) * 256 * ms256
            report["seed_model_hours"] = [first / 3.6e6, second / 3.6e6]
            report["two_seed_model_hours"] = (first + second) / 3.6e6
        results.append(report)
        print(report, flush=True)
    (out / "benchmark.json").write_text(json.dumps(results, indent=2))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--instance-file", type=Path, required=True)
    p.add_argument("--verifier-dir", required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--seed", type=int, default=42)
    p.add_argument("--steps", type=int, default=160)
    p.add_argument("--samples", type=int, default=512)
    p.add_argument("--chains", type=int, default=32)
    p.add_argument("--chunk", type=int, default=256)
    p.add_argument("--resume", type=Path)
    p.add_argument("--train-only", action="store_true")
    p.add_argument("--d-wave", action="store_true")
    p.add_argument("--check-small", action="store_true")
    p.add_argument("--fit", type=int, default=8192)
    p.add_argument("--holdout", type=int, default=16384)
    p.add_argument("--edges", type=int, default=1)
    p.add_argument("--burn", type=int, default=64)
    p.add_argument("--shift", type=float, default=-56.6)
    p.add_argument("--benchmark-only", action="store_true")
    args = p.parse_args()
    if args.chains < 2 or args.edges < 1 or args.chunk < 1:
        p.error("Need at least two chains, one edge and a positive chunk size")
    if min(args.fit, args.holdout) < 256 or any(
        n % args.chains for n in (args.samples, args.fit, args.holdout)
    ):
        p.error("Use multiples of --chains and at least 256 fit and holdout samples")
    sys.path.insert(0, args.verifier_dir)
    from qrec_verify import hamiltonians

    args.out.mkdir(parents=True, exist_ok=True)
    inst = json.loads(args.instance_file.read_text())
    if args.check_small:
        return check_small()
    system = hamiltonians.build(inst)
    if args.benchmark_only:
        return benchmark(
            inst,
            args.out,
            system.hilbert.random_state(jax.random.key(args.seed), size=256),
        )
    model = models_v2.build_stage_a(inst)
    if args.d_wave:
        from models_v1 import _square_geometry, compute_physics_pairing_kernel

        L = int(np.sqrt(system.n_sites))
        *_, r, ks = _square_geometry(L, L)
        kernel = compute_physics_pairing_kernel(
            r, ks, model.n_f, "Hubbard", delta_d=0.25
        )
        model = model.clone(f_init=tuple(kernel))
    params = train(args, system, model)
    if not args.train_only:
        evaluate(args, inst, system, params)


if __name__ == "__main__":
    main()
