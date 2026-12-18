"""Small-parameter real SR for the triangular signed DSL Lanczos states.

Rank snapshots on new chains, then report a separate holdout estimate.
The validation minimum is selection-biased and is never the reported score.
"""
import argparse
import itertools
import json
import sys
import time
from pathlib import Path

import jax
jax.config.update("jax_enable_x64", True)

import flax.serialization
import jax.numpy as jnp
from jax.flatten_util import ravel_pytree
import netket as nk
import numpy as np

if __package__:
    from . import models_dsl_lanczos_v2 as models
else:
    import models_dsl_lanczos_v2 as models

BUILDERS = {"one": models.build_model, "jastrow": models.build_jastrow, "two": models.build_two_ls}


def check_ed(hamiltonians):
    """Compare all three sectors against direct H action in the 16-site Sz=0 space."""
    model = models.build_two_ls({"n_sites": 16})
    up = np.array(list(itertools.combinations(range(16), 8)))
    bits = (1 << up).sum(1)
    x = 2 * ((bits[:, None] >> np.arange(16)) & 1) - 1
    down = np.where(x < 0)[1].reshape(up.shape)
    sign = (-1.) ** up.sum(1)
    bare = sign[:, None] * np.column_stack([
        np.linalg.det(u[up]) * np.linalg.det(u[down]) for u in np.asarray(model.orbitals)
    ])
    lookup = np.full(1 << 16, -1)
    lookup[bits] = np.arange(len(bits))
    cluster = hamiltonians.triangular_cluster("LxL", 4)

    def apply_k(psi):
        result = -model.shift * psi
        for kind, exchange in (("nn", 1.), ("nnn", .125)):
            for i, j, _ in cluster[kind]:
                opposite = x[:, i] != x[:, j]
                result += exchange * (x[:, i] * x[:, j])[:, None] * psi
                flipped = bits[opposite] ^ (1 << i) ^ (1 << j)
                result[opposite] += 2 * exchange * psi[lookup[flipped]]
        return result

    first = apply_k(bare)
    reference = np.stack([bare, first, apply_k(first)], axis=-1)
    basis = jax.jit(model.basis)
    actual = np.concatenate([np.asarray(basis(chunk)) for chunk in np.split(x, 30)])
    errors = np.linalg.norm(actual - reference, axis=(0, 1)) / np.linalg.norm(reference, axis=(0, 1))
    np.testing.assert_allclose(errors, 0., atol=1.e-10)
    print("16-site relative errors for D, KD, K²D", errors, flush=True)


def benchmark(model, variables, samples, batch):
    """Time synchronized warm calls, including evaluation of every sector."""
    from jax import export

    f = jax.jit(model.apply)
    b, = export.symbolic_shape("b")
    spec = jax.ShapeDtypeStruct((b, samples.shape[-1]), jnp.float64)
    exported = export.deserialize(export.export(f)(variables, spec).serialize(vjp_order=0))
    x = jnp.asarray(np.resize(samples, (max(64, batch), samples.shape[-1])), jnp.float64)
    errors = {}
    for n in (7, 64):
        direct = model.apply(variables, x[:n])
        actual = exported.call(variables, x[:n])
        errors[n] = float(jnp.max(jnp.abs(actual - direct)))
        np.testing.assert_allclose(actual, direct, rtol=0, atol=1.e-8)
    timings = {}
    for n in sorted({batch, 1024, 4096}):
        inputs = jnp.asarray(np.resize(samples, (n, samples.shape[-1])), jnp.float64)
        f(variables, inputs).block_until_ready()
        times = []
        for _ in range(7):
            start = time.perf_counter()
            f(variables, inputs).block_until_ready()
            times.append((time.perf_counter() - start) * 1000 / n)
        timings[n] = float(np.median(times))
    # The local verifier sets state.n_discard_per_chain=0. NetKet 3.22.4
    # then skips per-call discards, leaving one sweep per 256-sweep chunk.
    # Include the requested full burn as a separate planning scenario.
    costs = {}
    for burn in (16, 4096):
        costs[burn] = []
        for chains, replicas in ((256, 16), (1024, 1)):
            proposals = (burn * chains + 65536) * replicas * samples.shape[-1]
            n_conn = 6 * samples.shape[-1] + 1
            connected = 65536 * (n_conn + 1)
            if replicas == 1:
                # own_local_energy_fn pads both the reference and connected
                # calls independently, even for just two rows at chunk 256.
                per = max(1, 4 * batch // n_conn)
                def padded(size):
                    return ((size + batch - 1) // batch) * batch

                connected = 4 * sum(
                    padded(rows) + padded(rows * n_conn)
                    for rows in (min(per, 16384 - i) for i in range(0, 16384, per))
                )
            seconds = (proposals * timings[chains * replicas] + connected * timings[batch]) / 1000
            costs[burn].append(seconds)
    return dict(export_max_abs=errors, ms_per_config=timings, projected_forward_seconds=costs)


def sr_update(theta, jac, energy, lr, damping):
    """Solve in parameter space. Scale damping by each observable's variance."""
    jac = jac - jac.mean(0)
    metric = jac.T @ jac / len(jac)
    force = jac.T @ (energy - energy.mean()) / len(jac)
    regularizer = damping * np.maximum(np.diag(metric), 1.e-6)
    direction = np.linalg.solve(metric + np.diag(regularizer), force)
    step = lr * direction
    # Bound the RMS first-order change in log amplitude.
    step /= max(1., np.sqrt(step @ metric @ step) / .05)
    if not np.isfinite(step).all():
        raise FloatingPointError("Nonfinite SR update")
    return theta - step


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--instance-file", required=True, type=Path)
    ap.add_argument("--verifier-dir", required=True, type=Path)
    ap.add_argument("--out-dir", required=True, type=Path)
    ap.add_argument("--arch", choices=BUILDERS, default="two")
    ap.add_argument("--n-steps", type=int, default=20)
    ap.add_argument("--n-samples", type=int, default=2048)
    ap.add_argument("--n-chains", type=int, default=64)
    ap.add_argument("--n-discard", type=int, default=16)
    ap.add_argument("--eval-samples", type=int, default=8192)
    ap.add_argument("--chunk-size", type=int, default=256)
    ap.add_argument("--lr", type=float, default=.025)
    ap.add_argument("--damping", type=float, default=.05)
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--check-ed", action="store_true")
    ap.add_argument("--benchmark", action="store_true")
    args = ap.parse_args()
    if args.n_steps < 0 or args.n_discard < 0 or args.n_chains < 2:
        ap.error("Need nonnegative steps/discards and at least two chains")
    for size in (args.n_samples, args.eval_samples):
        if size < args.n_chains or size % args.n_chains:
            ap.error("Sample counts must be positive multiples of n-chains")
    if args.chunk_size <= 0 or args.damping <= 0 or args.lr <= 0:
        ap.error("Need positive chunk size, damping and learning rate")
    sys.path.insert(0, str(args.verifier_dir.resolve()))
    from qrec_verify import hamiltonians

    if args.check_ed:
        check_ed(hamiltonians)
    start = time.perf_counter()
    inst = json.loads(args.instance_file.read_text())
    system = hamiltonians.build(inst)
    n = int(inst["n_sites"])
    model = BUILDERS[args.arch](inst)
    out = args.out_dir
    out.mkdir(parents=True, exist_ok=True)

    def state(count, seed, variables=None):
        sampler = nk.sampler.MetropolisExchange(system.hilbert, graph=system.graph,
                                                n_chains=args.n_chains, sweep_size=n)
        return nk.vqs.MCState(sampler=sampler, model=model, n_samples=count, seed=seed,
                              sampler_seed=seed, variables=variables,
                              n_discard_per_chain=args.n_discard, chunk_size=args.chunk_size)

    def measure(vs, step, split, seed):
        tic = time.perf_counter()
        local = np.asarray(vs.local_estimators(system.hamiltonian)).real
        if not np.isfinite(local).all():
            raise FloatingPointError("Nonfinite local energy")
        chains = local.reshape(args.n_chains, -1).mean(1) / (4 * n)
        rec = dict(step=step, split=split, seed=seed, samples=local.size,
                   e_site=float(chains.mean()),
                   err_site=float(chains.std(ddof=1) / np.sqrt(len(chains))),
                   var_total=float(local.var()), measure_s=time.perf_counter() - tic,
                   alpha=np.asarray(vs.parameters["alpha"]).tolist())
        print(json.dumps(rec), flush=True)
        with (out / "history.jsonl").open("a") as stream:
            print(json.dumps(rec), file=stream)
        return rec, local.reshape(-1)

    print(inst["instance_id"], args.arch, jax.devices(), flush=True)
    vs = state(args.n_samples, args.seed)
    theta, unpack = ravel_pytree(vs.parameters)
    jacobian = jax.jit(jax.jacfwd(lambda p, x: model.apply({"params": unpack(p)}, x).real))
    snapshots = {}
    (out / "history.jsonl").write_text("")
    for step in range(args.n_steps + 1):
        if step in (0, args.n_steps // 2, args.n_steps):
            snapshots[step] = flax.serialization.to_bytes(vs.variables)
        if step == args.n_steps:
            break
        _, energy = measure(vs, step, "train", args.seed)
        x = vs.samples.reshape((-1, n))
        jac = np.asarray(jacobian(theta, x))
        theta = sr_update(theta, jac, energy, args.lr, args.damping)
        vs.parameters = unpack(theta)
        vs.reset()
    (out / "state_last.msgpack").write_bytes(snapshots[args.n_steps])
    training_s = time.perf_counter() - start
    validation = []
    for idx, (step, raw) in enumerate(snapshots.items(), 1):
        seed = args.seed + idx
        fresh = state(args.eval_samples, seed, flax.serialization.from_bytes(vs.variables, raw))
        rec, _ = measure(fresh, step, "validation", seed)
        validation.append(rec)
    best = min(validation, key=lambda r: r["e_site"])["step"]
    (out / "state_best.msgpack").write_bytes(snapshots[best])
    seed = args.seed + len(validation) + 1
    test = state(args.eval_samples, seed, flax.serialization.from_bytes(vs.variables, snapshots[best]))
    holdout, _ = measure(test, best, "holdout", seed)
    summary = dict(instance_id=inst["instance_id"], arch=args.arch, n_params=int(theta.size),
                   n_steps=args.n_steps, selected_step=best, validation=validation, holdout=holdout,
                   training_s=training_s, elapsed_s=time.perf_counter() - start)
    if args.benchmark:
        samples = np.asarray(test.samples).reshape((-1, n))
        summary["benchmark"] = benchmark(model, test.variables, samples, args.chunk_size)
    (out / "train_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary), flush=True)


if __name__ == "__main__":
    main()
