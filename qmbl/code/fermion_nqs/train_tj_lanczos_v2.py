"""Target 4. SR, fresh-chain Ritz fitting, independent energy and export checks."""

import argparse
import itertools
import json
import sys
import time
from pathlib import Path

import flax.serialization as fs
import jax
import jax.numpy as jnp
import models_tj_lanczos_v2 as model
import numpy as np
from jax.flatten_util import ravel_pytree

jax.config.update("jax_enable_x64", True)


def variables(base, shift, alpha, beta=0.0):
    return {
        "params": dict(
            base["params"],
            shift=jnp.array([shift]),
            alpha=jnp.array(alpha),
            beta=jnp.array([beta]),
        )
    }


def check_small():
    from qrec_verify import hamiltonians
    from scipy.sparse import coo_matrix

    n, nf = 9, 3
    inst = {
        "instance_id": "tJ/square_9_P_h3_J0.4",
        "model": "tJ",
        "lattice": "square",
        "n_sites": n,
        "boundary": "P",
        "params": {"t": 1, "J": 0.4, "N_up": nf, "N_dn": nf, "nn_term": True},
    }
    h = hamiltonians.build(inst).hamiltonian
    sites = set(range(n))
    x = np.array(
        [
            [i in d for i in range(n)] + [i in u for i in range(n)]
            for d in itertools.combinations(range(n), nf)
            for u in itertools.combinations(sorted(sites - set(d)), nf)
        ],
        np.int8,
    )
    index = {row.tobytes(): i for i, row in enumerate(x)}
    y, t = map(np.asarray, h.get_conn_padded(jnp.asarray(x)))
    a, b = np.nonzero(t)
    c = np.array([index[row.tobytes()] for row in y[a, b]])
    hops = flips = 0
    for i, j, hij in zip(a, c, t[a, b]):
        if i == j:
            continue
        pairs = np.flatnonzero(x[i] != x[j]).reshape(-1, 2)
        parity = sum(int(x[i, l + 1 : r].sum()) for l, r in pairs)
        if len(pairs) == 1:
            hops += 1
            assert hij == -((-1) ** parity)
        else:
            flips += 1
            assert len(pairs) == 2 and hij == -0.2 * (-1) ** parity
    assert hops and flips
    print("states, signed hops, exchanges", len(x), hops, flips)
    H = coo_matrix((t[a, b], (a, c)), shape=(len(x),) * 2).tocsr()
    V = coo_matrix(
        (np.where((a != c) & (abs(t[a, b]) == 1), 0.0, t[a, b]), (a, c)), shape=H.shape
    ).tocsr()
    shift = -3.7
    base = model.build_base(inst)
    rng = np.random.default_rng(11)
    par = jax.tree.map(
        lambda v: v + rng.normal(size=v.shape) * 0.23,
        base.init(jax.random.key(3), x[:1]),
    )
    for order, builder in enumerate((model.build_one_ls, model.build_two_ls), 1):
        apply = jax.jit(builder(inst).apply, static_argnames=("basis", "extended"))
        for node in (False, True):
            p = jax.tree.map(jnp.asarray, par)
            if node:
                p["params"]["f_r"] = jnp.array([0.0, 1.0, 1.0] + [0.0] * 6)
            psi = np.exp(np.asarray(base.apply(p, x))).real
            assert np.linalg.norm(psi) > 0
            if node:
                assert (psi == 0).any()
            k1 = H @ psi - shift * psi
            ref = np.stack([psi, k1, H @ k1 - shift * k1, V @ psi], 1)[
                :, [*range(order + 1), 3]
            ]
            val, lj = apply(
                variables(p, shift, [0.0] * order), x, basis=True, extended=True
            )
            err = np.linalg.norm(
                np.asarray(val) * np.exp(np.asarray(lj[:, None])) - ref, axis=0
            ) / np.linalg.norm(ref, axis=0)
            print("order", order, "nodes", node, "relative L2", err)
            assert np.all(err < 1.0e-12)


def chains(system, base, params, seed, count, burn, nchains):
    import netket as nk
    from qrec_verify import tj

    vs = nk.vqs.MCState(
        sampler=tj.sampler(system, nchains),
        model=base,
        variables=params,
        n_samples=count,
        n_discard_per_chain=burn,
        seed=seed,
        sampler_seed=seed + 1,
    )
    return vs


def train(args, inst, system):
    from qrec_verify import tj

    n = system.n_sites
    base = model.build_base(inst)
    one = model.build_one_ls(inst)
    nf = base.spec["n_f"]
    init = tj.random_configurations(jax.random.key(args.seed), n, nf, nf, 1)
    p = base.init(jax.random.key(args.seed), init)
    if args.resume:
        p = fs.from_bytes(p, args.resume.read_bytes())
    theta, unpack = ravel_pytree(p)
    vs = chains(system, base, p, args.seed, args.samples, 1, args.chains)

    @jax.jit
    def update(theta, x, fraction):
        # Explicit 92x92 real SR metric, exact local energy via the 1-LS kernel.
        def logabs(t, y):
            return base.apply(unpack(t), y).real

        O = jax.vmap(jax.grad(logabs), in_axes=(None, 0))(theta, x)
        O = O - O.mean(0)
        vals, _ = one.apply(variables(unpack(theta), 0.0, [0.0]), x, basis=True)
        E = vals[:, 1] / vals[:, 0]
        metric = O.T @ O / len(x)
        force = O.T @ (E - E.mean()) / len(x)
        reg = 0.01 * 0.1**fraction
        delta = jnp.linalg.solve(metric + reg * jnp.eye(len(theta)), force)
        eta = 0.08 * (0.55 + 0.45 * jnp.cos(jnp.pi * fraction))
        # Bound the RMS change of log amplitude.
        scale = jnp.minimum(eta, 0.15 / jnp.sqrt(1.0e-16 + force @ delta))
        return theta - scale * delta, E.mean() / n, E.var(), scale

    start = time.perf_counter()
    for i in range(args.steps):
        vs.variables = unpack(theta)
        x = vs.sample(n_discard_per_chain=32 if not i else 1).reshape(-1, 2 * n)
        theta, e, var, scale = update(theta, x, i / args.steps)
        if i % 10 == 0 or i == args.steps - 1:
            print(
                "SR",
                i,
                float(e),
                float(var),
                float(scale),
                round(time.perf_counter() - start, 2),
                flush=True,
            )
            if not np.isfinite(theta).all():
                raise FloatingPointError("SR divergence")
            (args.out / "base.msgpack").write_bytes(fs.to_bytes(unpack(theta)))
    return unpack(theta)


def estimators(inst, system, edges):
    """B = [1,K,K²,V_J+24] psi0. Last two K B columns use unbiased
    importance sampling of verifier edges, with exact lower powers as
    control variates. No edge sampling inside the submitted wavefunction.
    """
    two = model.build_two_ls(inst)

    def basis(v, x):
        z, j = two.apply(v, x, basis=True, extended=True)
        return z.at[:, 3].add(24 * z[:, 0]), j

    @jax.jit
    def measure(v, x, key):
        z, j = basis(v, x)
        d, r, t, u = z.T
        y, h = system.hamiltonian.get_conn_padded(x)
        h = h.real
        # qrec_verify.tj places the diagonal first.
        diag = h[:, 0] - v["params"]["shift"][0]
        weights = abs(h[:, 1:]).cumsum(axis=1)
        total = weights[:, -1]
        rank = total[:, None] * jax.random.uniform(key, (len(x), edges))
        pick = 1 + jnp.argmax(weights[:, None, :] > rank[:, :, None], axis=-1)
        ix = jnp.arange(len(x))[:, None], pick
        ny, ly = basis(v, y[ix].reshape(-1, x.shape[1]))
        factor = jnp.sign(h[ix]) * jnp.exp(ly.reshape(pick.shape) - j[:, None])

        def act(residual, neighbor):
            return diag * residual + total * (
                factor * neighbor.reshape(pick.shape)
            ).mean(1)

        a, b = 5.0, 5.0
        kt = (
            act(t - a * r - b * d, ny[:, 2] - a * ny[:, 1] - b * ny[:, 0])
            + a * t
            + b * r
        )
        ku = act(u, ny[:, 3])
        return z, jnp.stack((r, t, kt, ku), 1)

    return basis, measure


def fit(args, inst, system, p, v, measure):
    from scipy.linalg import eigh

    n = system.n_sites
    vs = chains(
        system,
        model.build_base(inst),
        p,
        args.seed + 100,
        args.fit,
        args.burn,
        args.chains,
    )
    x = vs.samples.reshape(-1, 2 * n)
    data = []
    key = jax.random.key(args.seed + 102)
    for i in range(0, len(x), args.chunk):
        z, kz = map(
            np.asarray, measure(v, x[i : i + args.chunk], jax.random.fold_in(key, i))
        )
        data.append(np.hstack([z, kz]) / z[:, :1])
    data = np.concatenate(data)
    np.save(args.out / "fit.npy", data)
    _, r, t, u, _, _, kt, ku = data.T
    B = data[:, :4]
    S = B.T @ B / len(B)
    # Use Hermiticity to move K to the cheaper side. Subtract a*K+b
    # from the K² bra of <K^5>, restoring a*<K^4>+b*<K^3> exactly.
    h22 = (t - 5 * r - 5) * kt + 5 * t * t + 5 * r * t
    H = np.array(
        [
            [r, r * r, r * t, r * u],
            [r * r, r * t, t * t, t * u],
            [r * t, t * t, h22, u * kt],
            [r * u, t * u, u * kt, u * ku],
        ]
    ).mean(-1)
    coeffs = []
    for i, name in enumerate(["0", "1", "2", "2j"], 1):
        e, vec = eigh(H[:i, :i], S[:i, :i])
        c = np.pad(vec[:, 0], (0, 4 - i))
        c /= c[0] + 24 * c[3]
        coeffs.append(c)
        print("fit", name, (args.shift + e[0]) / n, c, flush=True)
        state = p if i == 1 else variables(p, args.shift, c[1 : min(3, i)], c[3])
        (args.out / f"ls{name}.msgpack").write_bytes(fs.to_bytes(state))
    return np.stack(coeffs), x


def corrected_sampler(inst, basis, nchains):
    """Propose a full sweep reversible for |base|², correct to |B c|².
    Mix in symmetric single swaps for support at exact base nodes.
    """
    base = model.build_base(inst)
    n = inst["n_sites"]
    bonds = jnp.asarray(base.spec["bonds"])
    chain = jnp.arange(nchains)

    def target(v, x, c):
        z, j = basis(v, x)
        return j + jnp.log(abs(z @ c))

    @jax.jit
    def step(p, v, c, x, lp, key):
        keys = jax.random.split(key, 7)
        shape = (n, nchains)
        a, b = bonds[:, jax.random.randint(keys[0], shape, 0, bonds.shape[1])]
        local = jax.random.uniform(keys[1], shape) < 0.75
        i = jnp.where(local, a, jax.random.randint(keys[2], shape, 0, n))
        j = jnp.where(local, b, jax.random.randint(keys[3], shape, 0, n))
        thresholds = -0.5 * jax.random.exponential(keys[4], shape)

        def swap(y, a, b):
            return (
                y.at[chain, a]
                .set(y[chain, b])
                .at[chain, b]
                .set(y[chain, a])
                .at[chain, a + n]
                .set(y[chain, b + n])
                .at[chain, b + n]
                .set(y[chain, a + n])
            )

        def proposal(carry, inputs):
            old, prev = carry
            a, b, threshold = inputs
            new = swap(old, a, b)
            val = base.apply(p, new).real
            ok = val - prev > threshold
            return (jnp.where(ok[:, None], new, old), jnp.where(ok, val, prev)), None

        initial = base.apply(p, x).real
        (y, end), _ = jax.lax.scan(proposal, (x, initial), (i, j, thresholds))
        direct = jax.random.uniform(keys[5], (nchains,)) < 0.1
        y = jnp.where(direct[:, None], swap(x, i[0], j[0]), y)
        new = target(v, y, c)
        delta = new - lp + jnp.where(direct, 0.0, initial - end)
        ok = delta > -0.5 * jax.random.exponential(keys[6], (nchains,))
        return jnp.where(ok[:, None], y, x), jnp.where(ok, new, lp), ok.mean()

    return jax.jit(target), step


def holdout(args, inst, system, p, v, coeffs, basis, measure):
    from qrec_verify import tj

    base = model.build_base(inst)
    one = model.build_one_ls(inst)
    n, nf = system.n_sites, base.spec["n_f"]
    initial, step = corrected_sampler(inst, basis, args.chains)

    @jax.jit
    def e0(p, x):
        z, _ = one.apply(variables(p, args.shift, [0.0]), x, basis=True)
        return z[:, 1] / z[:, 0]

    @jax.jit
    def e1(v, x, c):
        z, _ = basis(v, x)
        return (z[:, 1:3] @ c[:2]) / (z @ c)

    results = []
    for order, c in enumerate(coeffs):
        start = time.perf_counter()
        seed = args.seed + 200 + 10 * order
        key = jax.random.key(seed)
        acceptance = []
        if order == 0:
            x = chains(
                system, base, p, seed, args.holdout, args.burn, args.chains
            ).samples
            x = x.swapaxes(0, 1).reshape(-1, 2 * n)
        else:
            x = tj.random_configurations(
                jax.random.key(seed + 1), n, nf, nf, args.chains
            ).astype(jnp.int8)
            lp = initial(v, x, c)
            rows = []
            for i in range(args.burn + args.holdout // args.chains):
                x, lp, acc = step(p, v, c, x, lp, jax.random.fold_in(key, i))
                if i >= args.burn:
                    rows.append(x)
                    acceptance.append(acc)
            x = jnp.concatenate(rows)
        print(
            "held-out sampling",
            order,
            len(x),
            round(time.perf_counter() - start, 2),
            flush=True,
        )
        estimates = []
        for i in range(0, len(x), args.chunk):
            xx = x[i : i + args.chunk]
            if order == 0:
                value = e0(p, xx)
            elif order == 1:
                value = e1(v, xx, c)
            else:
                z, kz = measure(v, xx, jax.random.fold_in(jax.random.key(seed + 2), i))
                value = (kz @ c) / (z @ c)
            estimates.append(np.asarray(value))
        energies = (args.shift + np.concatenate(estimates).reshape(-1, args.chains)) / n
        if not np.isfinite(energies).all():
            raise FloatingPointError("Nonfinite local energy")
        name = ["0", "1", "2", "2j"][order]
        np.save(args.out / f"holdout{name}.npy", energies)
        row = {
            "state": name,
            "energy": float(energies.mean()),
            "chain_se": float(energies.mean(0).std(ddof=1) / np.sqrt(args.chains)),
            "samples": len(x),
            "acceptance": float(np.mean(acceptance)) if acceptance else None,
            "seconds": time.perf_counter() - start,
        }
        results.append(row)
        print(row, flush=True)
        (args.out / "energy.json").write_text(json.dumps(results, indent=2))


def benchmark(inst, out, x):
    """Warm synchronized median latency, including dispatch. No verifier I/O."""
    from jax import export

    x = jnp.asarray(x[:256], jnp.float64)
    (b,) = export.symbolic_shape("b")
    shape = jax.ShapeDtypeStruct((b, x.shape[1]), x.dtype)
    results = []
    for order, builder in enumerate(
        [model.build_base, model.build_one_ls, model.build_two_ls]
    ):
        v = jax.device_put(
            fs.msgpack_restore((out / f"ls{order}.msgpack").read_bytes())
        )
        fn = jax.jit(builder(inst).apply)
        saved = export.export(fn)(v, shape)
        errors = []
        for size in (7, 64):
            direct = fn(v, x[:size])
            actual = saved.call(v, x[:size])
            assert np.isfinite(direct).all()
            np.testing.assert_allclose(actual, direct, rtol=0.0, atol=1.0e-9)
            errors.append(float(jnp.max(abs(actual - direct))))
        times = []
        for size in (64, 128, 256):
            batch = x[:size]
            fn(v, batch).block_until_ready()
            runs = []
            for _ in range(5):
                t = time.perf_counter()
                fn(v, batch).block_until_ready()
                runs.append((time.perf_counter() - t) * 1000 / size)
            times.append(float(np.median(runs)))
        row = {
            "order": order,
            "device": jax.devices()[0].device_kind,
            "export_max_7_64": errors,
            "ms_per_eval_64_128_256": times,
        }
        if inst["n_sites"] == 64:
            # Frozen verifier minimum budget. Seed 1 NetKet chunks all
            # 769 connections and denominators. Seed 2 with chunk 256
            # pads each denominator and 769 connections to 5 chunks.
            a, b128, c = times
            samples = 131072
            first = (samples + 256 * 64) * 64 * a + samples * 770 * b128
            second = (samples + 256 * 128) * 64 * b128 + samples * 1280 * c
            row["seed_model_hours"] = [first / 3.6e6, second / 3.6e6]
        results.append(row)
        print(row, flush=True)
    (out / "benchmark.json").write_text(json.dumps(results, indent=2))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--instance-file", type=Path, required=True)
    parser.add_argument("--verifier-dir", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--resume", type=Path)
    parser.add_argument("--check-small", action="store_true")
    parser.add_argument("--benchmark-only", action="store_true")
    parser.add_argument("--train-only", action="store_true")
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--steps", type=int, default=400)
    parser.add_argument("--samples", type=int, default=2048)
    parser.add_argument("--chains", type=int, default=64)
    parser.add_argument("--burn", type=int, default=128)
    parser.add_argument("--chunk", type=int, default=64)
    parser.add_argument("--fit", type=int, default=32768)
    parser.add_argument("--holdout", type=int, default=65536)
    parser.add_argument("--edges", type=int, default=2)
    parser.add_argument("--shift", type=float, default=-41.0)
    args = parser.parse_args()
    if (
        args.chains < 2
        or min(args.edges, args.chunk, args.samples, args.burn) < 1
        or args.steps < 0
    ):
        parser.error("Invalid sampling or training budget")
    if min(args.fit, args.holdout) < 256 or any(
        k % args.chains for k in (args.fit, args.holdout, args.samples)
    ):
        parser.error(
            "Use multiples of --chains and at least 256 fit and holdout samples"
        )
    sys.path.insert(0, args.verifier_dir)
    from qrec_verify import hamiltonians, tj

    args.out.mkdir(parents=True, exist_ok=True)
    if args.check_small:
        return check_small()
    inst = json.loads(args.instance_file.read_text())
    system = hamiltonians.build(inst)
    if args.benchmark_only:
        nf = system.meta["n_up"]
        return benchmark(
            inst,
            args.out,
            tj.random_configurations(
                jax.random.key(args.seed), system.n_sites, nf, nf, 256
            ),
        )
    p = train(args, inst, system)
    if args.train_only:
        return
    v = variables(p, args.shift, [0.0, 0.0])
    basis, measure = estimators(inst, system, args.edges)
    coeffs, x = fit(args, inst, system, p, v, measure)
    benchmark(inst, args.out, x)
    holdout(args, inst, system, p, v, coeffs, basis, measure)


if __name__ == "__main__":
    main()
