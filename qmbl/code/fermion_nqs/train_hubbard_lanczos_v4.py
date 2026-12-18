"""Target 5 v4. Independent base chains for SR, guards, fitting and holdout."""

import argparse
import json
import resource
import sys
import time
from pathlib import Path

import flax.serialization as fs
import jax

jax.config.update("jax_enable_x64", True)
import jax.numpy as jnp
import models_hubbard_lanczos_v3 as v3
import models_hubbard_lanczos_v4 as v4
import models_v2
import numpy as np
import train_hubbard_lanczos_v3 as training
from scipy.linalg import eigh
from scipy.optimize import minimize

BUILD = {2: v4.build_v4_two, 3: v4.build_v4_three}


def variables(
    base, shift, order, coeff=None, outer=None, quad=None, tilt=None, center=None
):
    p = dict(
        base["params"],
        shift=np.array([float(shift)]),
        outer=np.zeros(6) if outer is None else outer,
        coeff=np.eye(7 if order == 2 else 9)[0] if coeff is None else coeff,
    )
    if order == 3:
        p.update(
            quad=np.eye(3)[0] if quad is None else quad,
            tilt=np.zeros(6) if tilt is None else tilt,
            center=np.zeros(6) if center is None else center,
        )
    return jax.device_put({"params": p})


def check_small():
    """Explicit signed paths of the verifier operator, no minor updates."""
    from qrec_verify import hamiltonians

    inst = json.loads(
        (
            Path(__file__).resolve().parents[1]
            / "instances/Hubbard/square_16_P_7_8.json"
        ).read_text()
    )
    system = hamiltonians.build(inst)
    base = models_v2.build_stage_a(inst)
    x = np.asarray(
        system.hilbert.random_state(jax.random.key(76), size=10, dtype=jnp.int8)
    )
    rng = np.random.default_rng(43)
    par = jax.tree.map(
        lambda a: a + rng.normal(size=a.shape) * 0.13,
        base.init(jax.random.key(7), x[:1]),
    )
    shift = -11.7

    @jax.jit
    def connected(x):
        return system.hamiltonian.get_conn_padded(x)

    def edges(rows):
        y, h = map(np.asarray, connected(jnp.asarray(rows)))
        return y, h.real

    def b(x):
        return (x[:, :16] * x[:, 16:]).sum(1) - 4.0

    @jax.jit
    def psi(p, x):
        return jnp.exp(base.apply(p, x)).real

    def act(h, vals, here):
        return (h * vals.reshape(h.shape)).sum(1) - shift * here

    y, h = edges(x)
    y = y.reshape(-1, 32)
    z, g = edges(y)
    # Compact distinct grandchildren before enumerating all their edges.
    z, ix = np.unique(z.reshape(-1, 32), axis=0, return_inverse=True)
    w, t = edges(z)
    funcs = {
        k: jax.jit(build(inst).apply, static_argnames=("basis",))
        for k, build in BUILD.items()
    }
    for node in (False, True):
        if node:
            par["params"]["f_r"] = jnp.array([2.0, 1.0, 0.2, 1.0] + [0.0] * 12)
        px, py, pz, pw = [np.asarray(psi(par, a.reshape(-1, 32))) for a in (x, y, z, w)]
        kx, ky, kz = act(h, py, px), act(g, pz[ix], py), act(t, pw, pz)
        qx, qy = act(h, ky, kx), act(g, kz[ix], ky)

        def columns(x, p, k, q, edges, bp):
            return np.stack(
                [
                    p,
                    k,
                    q,
                    b(x) * p,
                    b(x) ** 2 * p,
                    b(x) * k,
                    act(edges, bp, b(x) * p) - b(x) * k,
                ],
                1,
            )

        ref = columns(x, px, kx, qx, h, b(y) * py)
        ry = columns(y, py, ky, qy, g, (b(z) * pz)[ix])
        actions = np.stack([act(h, r, p) for r, p in zip(ry.T, ref.T)], 1)
        # Independent torus implementation of the six outer invariants.
        dn, up = x.reshape(-1, 2, 4, 4).astype(float).transpose(1, 0, 2, 3)
        d, hol = dn * up, (1 - dn) * (1 - up)
        spin, charge = dn - up, dn + up - 14 / 16

        def neighbors(v):
            return sum(np.roll(v, t, axis) for t in (-1, 1) for axis in (1, 2))

        def total(v):
            return v.sum((1, 2))

        nnn = sum(np.roll(spin, (i, j), (1, 2)) for i in (-1, 1) for j in (-1, 1))
        features = np.column_stack(
            [
                b(x),
                total(d * (neighbors(hol) == 0)),
                total(hol * (neighbors(d) == 0)),
                total(spin * neighbors(spin)) / 2,
                total(charge * neighbors(charge)) / 2,
                total(spin * nnn) / 2,
            ]
        )
        for order, fn in funcs.items():
            quad = np.array([1.0, -0.18, 0.006])
            tilt = rng.normal(size=6) * 0.03
            if order == 3:
                ref = np.column_stack(
                    (
                        ref,
                        act(h, qy, qx),
                        (ref[:, :3] @ quad) * np.expm1(features @ tilt),
                    )
                )
            v = variables(
                par, shift, order, rng.normal(size=ref.shape[1]), tilt, quad, tilt
            )
            raw, lj, feat, ac = map(np.asarray, fn(v, x, basis=True))
            np.testing.assert_allclose(features, feat)

            def error(a, r):
                return np.linalg.norm(a - r, axis=0) / np.maximum(
                    np.linalg.norm(r, axis=0), 1.0e-25
                )

            err = error(raw * np.exp(lj[:, None]), ref)
            print("4x4", order, "nodes", node, "relative", err, flush=True)
            assert err.max() < 1.0e-11
            valid = [0, 1, 3, 4, 5, 6] + ([2] if order == 3 else [])
            assert (
                error(ac[:, valid] * np.exp(lj[:, None]), actions[:, valid]).max()
                < 1.0e-11
            )
            amp = np.exp(np.asarray(fn(v, x))).real
            assert (
                error(amp, (ref @ v["params"]["coeff"]) * np.exp(features @ tilt))
                < 1.0e-11
            )


def benchmark(inst, state, x, order, repeats=3):
    """Synchronized exported model. Verifier 1.12 default sample budget."""
    from jax import export

    fn = jax.jit(BUILD[order](inst).apply)
    x = jnp.asarray(x, jnp.float64)
    (b,) = export.symbolic_shape("b")
    exported = export.export(fn)(state, jax.ShapeDtypeStruct((b, x.shape[1]), x.dtype))
    run = jax.jit(exported.call)
    device = jax.devices()[0]
    sizes = [7, 64] if order == 2 else [4, 16]
    if device.platform == "gpu":
        sizes += [128, 256] if order == 2 else [64, 128, 256]
    times = {}
    stats = {}
    for size in sizes:
        batch = x[jnp.arange(size) % len(x)]
        direct = fn(state, batch)
        compiled = run.lower(state, batch).compile()
        actual = compiled(state, batch)
        assert np.isfinite(actual).all()
        np.testing.assert_allclose(actual, direct, rtol=0, atol=1.0e-9)
        runs = []
        for _ in range(repeats):
            t = time.perf_counter()
            compiled(state, batch).block_until_ready()
            runs.append((time.perf_counter() - t) * 1000 / size)
        mem = compiled.memory_analysis()
        times[size] = float(np.median(runs))
        stats[size] = {
            "export_max": float(jnp.max(jnp.abs(actual - direct))),
            "ms_per_eval": times[size],
            "runs_ms_per_eval": runs,
            "compiled_temp_bytes": mem.temp_size_in_bytes,
            "device_peak_bytes": (device.memory_stats() or {}).get("peak_bytes"),
        }
        print("benchmark", order, size, stats[size], flush=True)
    chunks = [128, 256] if order == 2 else [64, 256]
    # Seed 2 pads the denominator as well as the 201 connections.
    count = 131072
    c = chunks[1]
    per = max(1, 4 * c // 201)

    def calls(n):
        return c * ((n + c - 1) // c + (n * 201 + c - 1) // c)

    second = 32 * ((4096 // per) * calls(per) + calls(4096 % per))
    # CPU-only planning proxy: assume v3's observed relative speedup carries
    # over. Kernel fusion and memory bandwidth can easily invalidate this.
    gpu = device.platform == "gpu"
    proxy = times[sizes[-1]] * 0.011 / 1.0370477841206593
    hours = []
    eval_counts = []
    for chains, chunk, le in zip([64, 128], chunks, [count * 202, second]):
        proposals = (count + 256 * chains) * 64
        eval_counts.append(proposals + le)
        hours.append(
            (
                (proposals * times[chains] + le * times[chunk])
                if gpu
                else (proposals + le) * proxy
            )
            / 3.6e6
        )
    report = {
        "device": device.device_kind,
        "batches": stats,
        "score_chunks": chunks,
        "projection_source": (
            "warm GPU timings"
            if gpu
            else "CPU proxy only: v3 A100 0.011 ms / v3 CPU 1.037 ms"
        ),
        "seed_model_evals": eval_counts,
        "seed_model_hours": hours,
        "two_seed_model_hours": sum(hours),
        "model_only_excludes_compile_checks_io": True,
        "wall_hours_using_v3_overhead": sum(hours) * 20.02 / 16.47,
        "seed_ms_per_eval_at_8h_before_overhead": [8 * 3.6e6 / n for n in eval_counts],
    }
    print(
        "projection",
        report["projection_source"],
        "model hours",
        hours,
        "approximate scoring wall hours",
        report["wall_hours_using_v3_overhead"],
        flush=True,
    )
    return report


def ratio(num, den, chains):
    n, d = [a.reshape(chains, -1).sum(1) for a in (num, den)]
    full = n.sum() / d.sum()
    loo = (n.sum() - n) / (d.sum() - d)
    return full, loo


def jackknife(loo):
    return float(np.sqrt(len(loo) - 1) * np.std(loo))


def joint(args, inst, system, base):
    """Refit 1-LS analytically, project out both linear directions in SR.

    Paired guards test base and corrected energies on independent chains.
    Check the cumulative change once more against the original checkpoint.
    """
    from jax.flatten_util import ravel_pytree

    if not args.joint_steps:
        return base, []
    original = base
    spec = models_v2.fermion_spec_v2(inst)
    _, unpack = ravel_pytree(base)
    model = v3.build_two_ls(inst)

    @jax.jit
    def powers(p, x):
        return model.apply(training.variables(p, args.shift, [0.0, 0.0]), x, basis=True)

    def evaluate(p, x):
        pairs = [powers(p, x[i : i + args.chunk]) for i in range(0, len(x), args.chunk)]
        vals, lj = [np.concatenate(z) for z in zip(*pairs)]
        return vals, lj

    def amplitude(theta, row, alpha):
        p = unpack(theta)["params"]
        rel = jnp.asarray(spec["rel_idx"])
        shell = jnp.asarray(spec["shell_of"])[rel]
        f = p["f_r"]

        def field(name):
            return jnp.pad(p[name], (0, 1))[shell]

        vals, lj, _bad = v3._one(
            row,
            ((f + f[jnp.asarray(spec["neg_idx"])]) / 2)[rel],
            field("v_nn_shell"),
            field("v_ss_shell"),
            p["g_gutzwiller"][0],
            p["g_dh"],
            jnp.asarray(spec["nn"]),
            spec["n_f"],
            inst["params"]["U"],
            args.shift,
            1,
        )
        denom = jax.lax.stop_gradient(vals[0])
        return (
            (vals[0] + alpha * vals[1])
            / denom
            * jnp.exp(lj - jax.lax.stop_gradient(lj))
        )

    derivative = jax.jit(jax.vmap(jax.grad(amplitude), in_axes=(None, 0, None)))

    def guard(before, after, alpha, seed, count):
        x = training.draw(args, inst, system, before, seed, count)
        v, lj = evaluate(before, x)
        u, lu = evaluate(after, x)
        scale = np.exp(lu - lj - np.mean(lu - lj))
        old = v / v[:, :1]
        new = u * scale[:, None] / v[:, :1]
        row = {}
        accept = True
        for name, a in (("base", 0.0), ("one", alpha)):

            def energy(z, a=a):
                psi = z[:, 0] + a * z[:, 1]
                return ratio(
                    psi * (z[:, 1] + a * z[:, 2]) / system.n_sites, psi**2, args.chains
                )

            e, l = energy(old)
            f, m = energy(new)
            err = jackknife(m - l)
            row[name] = {"delta": float(f - e), "se": err}
            accept &= bool(np.isfinite(err) and f - e + args.guard_sigma * err <= 0)
        w = new[:, 0] ** 2
        row["overlap_ess_fraction"] = float(w.mean() ** 2 / (w * w).mean())
        row["accepted"] = accept and row["overlap_ess_fraction"] > 0.5
        print("guard", seed, row, flush=True)
        return row

    history = []
    for step in range(args.joint_steps):
        seed = args.seed + 10 * step + 100
        x = training.draw(args, inst, system, base, seed, args.samples)
        v, _ = evaluate(base, x)
        z = v / v[:, :1]
        X, Y = z[:, :2], z[:, 1:]
        h = X.T @ Y
        e, c = eigh((h + h.T) / 2, X.T @ X)
        alpha = c[1, 0] / c[0, 0]
        theta, _ = ravel_pytree(base)
        D = np.concatenate(
            [
                derivative(theta, x[i : i + args.chunk], alpha)
                for i in range(0, len(x), args.chunk)
            ]
        )
        D -= X @ np.linalg.lstsq(X, D, rcond=1.0e-10)[0]
        psi = X @ [1, alpha]
        residual = Y @ [1, alpha] - e[0] * psi
        cov = D.T @ D / (psi @ psi)
        grad = D.T @ residual / (psi @ psi)
        delta = -np.linalg.solve(
            cov + np.diag(args.damping * np.diag(cov) + 1.0e-6), grad
        )
        if not np.isfinite(delta).all():
            raise FloatingPointError("nonfinite SR direction")
        delta *= min(args.lr, 0.12 / np.sqrt(max(delta @ cov @ delta, 1.0e-20)))
        candidate = unpack(theta + delta)
        row = guard(base, candidate, alpha, seed + 3, args.guard_samples)
        history.append(dict(step=step, alpha=float(alpha), **row))
        if row["accepted"]:
            base = candidate
    if base is not original:
        final = guard(
            original,
            base,
            alpha,
            args.seed + 10 * args.joint_steps + 100,
            2 * args.guard_samples,
        )
        history.append(dict(step="cumulative", **final))
        if not final["accepted"]:
            base = original
    return base, history


def measure_fn(system, model, edges):
    """One center and iid uniformly chosen nonzero off-diagonal edges.

    Return all amplitudes in units of Psi0(x), including at y nodes.
    Only the training/diagnostic estimator ever samples a connection.
    """

    @jax.jit
    def measure(v, x, key):
        y, h = system.hamiltonian.get_conn_padded(x)
        h = h.real
        diag = jnp.all(y == x[:, None, :], -1)
        legal = (h != 0) & ~diag
        n = legal.sum(1)
        ranks = jax.random.randint(key, (len(x), edges), 0, n[:, None])
        ix = (
            jnp.arange(len(x))[:, None],
            jnp.argmax(legal.cumsum(1)[:, None, :] > ranks[:, :, None], 2),
        )
        rows = jnp.concatenate([x[:, None, :], y[ix]], 1)
        f, lj, features, ac = model.apply(v, rows.reshape(-1, x.shape[1]), basis=True)
        f = f.reshape(len(x), edges + 1, -1)
        lj = lj.reshape(len(x), edges + 1)
        denom = f[:, 0, 0]
        diag = (diag * h).sum(1) - v["params"]["shift"][0]
        weights = jnp.column_stack([diag, h[ix] * n[:, None] / edges])
        return (
            f * jnp.exp(lj - lj[:, :1])[:, :, None] / denom[:, None, None],
            features.reshape(len(x), edges + 1, -1),
            ac[:: edges + 1] / denom[:, None],
            weights,
        )

    return measure


def collect(args, inst, system, base, measure, state, seed, count, chunk):
    start = time.perf_counter()
    x = training.draw(args, inst, system, base, seed, count)
    parts = []
    for i in range(0, count, chunk):
        key = jax.random.fold_in(jax.random.key(seed + 2), i)
        parts.append(tuple(map(np.asarray, measure(state, x[i : i + chunk], key))))
    data = tuple(np.concatenate(col) for col in zip(*parts))
    if not all(np.isfinite(a).all() for a in data):
        raise FloatingPointError("nonfinite basis or base sample at a node")
    print(
        "collected",
        count,
        "seed",
        seed,
        "seconds",
        time.perf_counter() - start,
        flush=True,
    )
    return data, x


def rayleigh(data, easy, projection, values):
    """B = exact-action part, U = residual. By Hermiticity
    <F,KF> = <2F-B,KB> + <U,KU>. Sample only KU.
    Projection coefficients are frozen before opening the holdout.
    """
    f, _, actions, h = data
    exact = f[:, :, easy] @ projection
    kexact = actions[:, easy] @ projection
    residual = values - exact
    kr = np.einsum("ne,ne...->n...", h, residual)
    return values[:, 0], 2 * values[:, 0] - exact[:, 0], kexact, residual[:, 0], kr


def solve(data, easy, ids):
    f = data[0][:, :, ids]
    projection = np.linalg.lstsq(data[0][:, 0, easy], f[:, 0], rcond=1.0e-10)[0]
    v, a, b, u, r = rayleigh(data, easy, projection, f)
    h = a.T @ b + u.T @ r
    # Whiten to handle the near-redundancy of the exponential direction.
    scale = np.maximum(np.linalg.norm(v, axis=0), 1.0e-14)
    s = v / scale
    d, p = eigh(s.T @ s)
    keep = d > 1.0e-9
    m = p[:, keep] / scale[:, None] / np.sqrt(d[keep])
    # On short runs the noisy last diagonal can produce a spurious
    # eigenstate almost orthogonal to the base. Penalize cancellations
    # in units of each column's RMS, leaving 1 and K unpenalized.
    ridge = (1024 / len(v)) ** 2
    penalty = ridge * scale**2
    penalty[:2] = 0
    _, c = eigh(m.T @ ((h + h.T) / 2 + np.diag(penalty)) @ m)
    result = m @ c[:, 0]
    if abs(result[0]) < 1.0e-10:
        raise FloatingPointError("unstable polynomial fit")
    return result / result[0], result @ h @ result


def fit(data, order):
    f, features, _actions, _h = data
    easy = [0, 1, 3, 4, 5, 6] if order == 2 else list(range(7))
    quad, _ = solve(data, easy, [0, 1, 2])
    c, linear = solve(data, easy, list(range(f.shape[2])))
    poly = f @ c
    center = features[:, 0].mean(0)
    scale = np.maximum(features[:, 0].std(0), 0.1)
    z = (features - center) / scale
    proj = np.linalg.pinv(f[:, 0, easy], rcond=1.0e-10)

    def loss(theta):
        log = z @ theta
        values = poly * np.exp(log)
        # Include derivatives of the fitted projection in the gradient.
        columns = np.concatenate([values[:, :, None], values[:, :, None] * z], axis=2)
        v, a, b, u, r = rayleigh(data, easy, proj @ columns[:, 0], columns)
        norm = v[:, 0] @ v[:, 0]
        e = (a[:, 0] @ b[:, 0] + u[:, 0] @ r[:, 0]) / norm
        grad = (
            a.T @ b[:, 0]
            + b.T @ a[:, 0]
            + u.T @ r[:, 0]
            + r.T @ u[:, 0]
            - 2 * e * (v.T @ v[:, 0])
        ) / norm
        penalty = 1 + (1024 / len(f)) ** 2
        return e + penalty * np.mean(log[:, 0] ** 2), grad[1:] + 2 * penalty * np.mean(
            log[:, 0, None] * z[:, 0], 0
        )

    opt = minimize(
        loss,
        np.zeros(6),
        jac=True,
        method="L-BFGS-B",
        bounds=[(-0.1, 0.1)] * 6,
        options={"maxiter": 40},
    )
    if not np.isfinite(opt.fun) or opt.fun > linear + 1.0e-7:
        raise FloatingPointError(opt.message)
    beta = opt.x / scale
    values = poly * np.exp((features - center) @ beta)
    return c, beta, center, quad, easy, proj @ values[:, 0], linear


def estimate(data, fit_result, args, n):
    c, beta, center, _, easy, projection, _ = fit_result
    f, features, _, _ = data
    values = (f @ c) * np.exp((features - center) @ beta)
    v, a, b, u, r = rayleigh(data, easy, projection, values)
    energy, loo = ratio(a * b + u * r, v * v, args.chains)
    # Self-normalization is consistent under base support. Also record
    # the leading finite-sample bias correction from deleting chains.
    corrected = energy + (args.chains - 1) * (energy - loo.mean())
    weights = v * v
    return {
        "bias_corrected_energy": float((corrected + args.shift) / n),
        "energy": float((energy + args.shift) / n),
        "chain_jackknife": jackknife(loo) / n,
        "weight_ess": float(weights.sum() ** 2 / (weights @ weights)),
        "samples": len(v),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--instance-file", type=Path, required=True)
    parser.add_argument("--verifier-dir", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--resume-base", type=Path)
    parser.add_argument("--check-small", action="store_true")
    parser.add_argument("--order", type=int, choices=[2, 3], default=3)
    for name, default in {
        "seed": 42,
        "steps": 600,
        "samples": 2048,
        "chains": 64,
        "burn": 128,
        "chunk": 128,
        "joint_steps": 40,
        "guard_samples": 8192,
        "fit": 65536,
        "holdout": 262144,
        "edges": 4,
        "cubic_chunk": 16,
        "shift": -56.6,
        "lr": 0.06,
        "damping": 0.03,
        "guard_sigma": 1.0,
    }.items():
        parser.add_argument(
            "--" + name.replace("_", "-"), type=type(default), default=default
        )
    args = parser.parse_args()
    sys.path.insert(0, args.verifier_dir)
    from qrec_verify import hamiltonians

    if args.check_small:
        return check_small()
    if (
        args.chains < 2
        or min(args.chunk, args.cubic_chunk, args.edges) < 1
        or args.joint_steps < 0
    ):
        parser.error(
            "need >=2 chains, positive chunks/edges and nonnegative joint steps"
        )
    for count in (args.samples, args.guard_samples, args.fit, args.holdout):
        if count < args.chains or count % args.chains:
            parser.error("sample counts must be positive multiples of --chains")
    if not args.resume_base and (args.steps < 1 or args.samples % args.chunk):
        parser.error("fresh training needs steps and a chunk dividing samples")
    start = time.perf_counter()
    args.out.mkdir(parents=True, exist_ok=True)
    inst = json.loads(args.instance_file.read_text())
    system = hamiltonians.build(inst)
    if args.resume_base:
        base = jax.device_put(fs.msgpack_restore(args.resume_base.read_bytes()))
        print("resumed", args.resume_base, flush=True)
    else:
        args.resume = None
        base = training.train(args, system, models_v2.build_stage_a(inst))
        (args.out / "stage_a.msgpack").write_bytes(fs.to_bytes(base))
    base, history = joint(args, inst, system, base)
    (args.out / "joint_base.msgpack").write_bytes(fs.to_bytes(base))
    summary = {
        "args": {
            k: str(v) if isinstance(v, Path) else v for k, v in vars(args).items()
        },
        "joint": history,
        "stages": {},
    }
    extra = {}
    for order in range(2, args.order + 1):
        model = BUILD[order](inst)
        measure = measure_fn(system, model, args.edges)
        state = variables(base, args.shift, order, **extra)
        chunk = args.chunk if order == 2 else args.cubic_chunk
        seed = args.seed + 10 * args.joint_steps + 1000 * order
        data, _ = collect(
            args, inst, system, base, measure, state, seed, args.fit, chunk
        )
        result = fit(data, order)
        c, beta, center, quad, _, _, linear = result
        state = variables(base, args.shift, order, c, beta, **extra)
        report = {
            "fit": estimate(data, result, args, system.n_sites),
            "linear_fit": float((linear + args.shift) / system.n_sites),
            "coeff": c.tolist(),
            "outer": beta.tolist(),
        }
        print("fit", order, report, flush=True)
        (args.out / f"ls{order}_v4.msgpack").write_bytes(fs.to_bytes(state))
        del data
        test, x = collect(
            args, inst, system, base, measure, state, seed + 10, args.holdout, chunk
        )
        report["holdout"] = estimate(test, result, args, system.n_sites)
        print("holdout", order, report["holdout"], flush=True)
        del test
        report["benchmark"] = benchmark(inst, state, x, order)
        summary["stages"][order] = report
        summary["elapsed_seconds"] = time.perf_counter() - start
        summary["process_peak_rss_bytes"] = resource.getrusage(
            resource.RUSAGE_SELF
        ).ru_maxrss * (1 if sys.platform == "darwin" else 1024)
        (args.out / "summary.json").write_text(
            json.dumps(summary, allow_nan=False, indent=2)
        )
        extra = {"quad": quad, "tilt": beta, "center": center}
        print(
            "finished",
            order,
            "elapsed",
            summary["elapsed_seconds"],
            "peak RSS",
            summary["process_peak_rss_bytes"],
            flush=True,
        )


if __name__ == "__main__":
    main()
