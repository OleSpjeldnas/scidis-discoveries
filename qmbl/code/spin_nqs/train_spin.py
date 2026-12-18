"""Train Spin NQS (LatticeViT or PeriodicResNet control) with NetKet VMC_SR (MinSR/SPRING).

Uses the QMBL verifier's own Hamiltonian builder (`qrec_verify.hamiltonians.build`)
so site ordering, bond signs, and Pauli units are guaranteed identical to `op_verify.py`.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import sys
import time

import flax
import jax
import jax.numpy as jnp
import netket as nk
import numpy as np
import optax

# Local import
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from models import build_control, build_model


def make_schedule(start: float, end: float, steps: int):
    if steps <= 1 or abs(start - end) < 1e-15:
        return start
    return optax.cosine_decay_schedule(init_value=start, decay_steps=steps, alpha=end / start)


def main() -> None:
    jax.config.update("jax_enable_x64", True)

    ap = argparse.ArgumentParser()
    ap.add_argument("--instance-file", required=True)
    ap.add_argument("--verifier-dir", required=True)
    ap.add_argument("--arch", choices=["vit", "resnet"], default="vit")
    ap.add_argument("--n-steps", type=int, default=400)
    ap.add_argument("--n-samples", type=int, default=2048)
    ap.add_argument("--n-chains", type=int, default=256)
    ap.add_argument("--n-discard", type=int, default=16)
    ap.add_argument("--chunk-size", type=int, default=512)
    ap.add_argument("--lr-start", type=float, default=0.05)
    ap.add_argument("--lr-end", type=float, default=0.005)
    ap.add_argument("--diag-shift-start", type=float, default=1e-2)
    ap.add_argument("--diag-shift-end", type=float, default=1e-4)
    ap.add_argument("--momentum", type=float, default=0.8)
    ap.add_argument("--grad-clip", type=float, default=0.0, help="Optional global-norm clip on SR parameter updates (0 disables)")
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--log-every", type=int, default=20)
    ap.add_argument("--resume", default=None)
    ap.add_argument("--out-dir", required=True)
    args = ap.parse_args()

    sys.path.insert(0, str(pathlib.Path(args.verifier_dir).resolve()))
    from qrec_verify import hamiltonians as Hmod

    inst = json.loads(pathlib.Path(args.instance_file).read_text())
    n_sites = int(inst["n_sites"])
    system = Hmod.build(inst)
    hi = system.hilbert
    H = system.hamiltonian
    g = system.graph

    model = build_model(inst) if args.arch == "vit" else build_control(inst)

    # Spin-conserving MetropolisExchange sampler over lattice graph (d_max=2)
    sampler = nk.sampler.MetropolisExchange(
        hi,
        graph=g,
        d_max=2,
        n_chains=args.n_chains,
        sweep_size=n_sites,
    )
    vstate = nk.vqs.MCState(
        sampler,
        model,
        n_samples=args.n_samples,
        n_discard_per_chain=args.n_discard,
        chunk_size=args.chunk_size,
        seed=args.seed,
    )

    if args.resume:
        raw = flax.serialization.msgpack_restore(pathlib.Path(args.resume).read_bytes())
        vstate.variables = raw if (isinstance(raw, dict) and "params" in raw) else {"params": raw}
        print(f"Resumed variables from {args.resume}")

    n_params = int(vstate.n_parameters)
    print(
        f"Instance: {inst['instance_id']} (N={n_sites}) | arch={args.arch} | "
        f"n_params={n_params} | devices={jax.devices()}"
    )

    lr_sched = make_schedule(args.lr_start, args.lr_end, args.n_steps)
    ds_sched = make_schedule(args.diag_shift_start, args.diag_shift_end, args.n_steps)
    if args.grad_clip and args.grad_clip > 0:
        optimizer = optax.chain(
            optax.clip_by_global_norm(args.grad_clip),
            optax.sgd(learning_rate=lr_sched),
        )
    else:
        optimizer = optax.sgd(learning_rate=lr_sched)

    driver = nk.driver.VMC_SR(
        H,
        optimizer,
        diag_shift=ds_sched,
        momentum=args.momentum if args.momentum > 0 else None,
        use_ntk=True,
        variational_state=vstate,
        chunk_size_bwd=args.chunk_size,
    )

    out_dir = pathlib.Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    best_path = out_dir / "state_best.msgpack"
    last_path = out_dir / "state_last.msgpack"
    history = []
    best_e_site = float("inf")
    best_ucb = float("inf")
    best_step = -1
    t0 = time.perf_counter()

    # Pauli units -> QMBL S.S per site = E / (4 * N)
    scale = 4.0 * n_sites

    def callback(step, log_data, _driver):
        nonlocal best_e_site, best_ucb, best_step
        est = log_data["Energy"]
        e_mean = float(np.real(est.mean))
        e_err = float(np.real(est.error_of_mean))
        e_var = float(np.real(est.variance))
        r_hat = float(est.R_hat) if est.R_hat is not None else float("nan")
        tau = float(est.tau_corr) if est.tau_corr is not None else float("nan")

        e_site = e_mean / scale
        sig_site = e_err / scale
        # V-score = N * Var(H) / (E - E_inf)^2 with E_inf = 0 for spin models (overflow-safe)
        if np.isfinite(e_mean) and np.isfinite(e_var) and abs(e_mean) < 1e150:
            v_score = float(n_sites * e_var / (e_mean * e_mean + 1e-30))
        else:
            v_score = float("inf")
        elapsed = time.perf_counter() - t0

        row = {
            "step": int(step),
            "energy_per_site": e_site,
            "sigma_per_site": sig_site,
            "variance_total": e_var,
            "v_score": v_score,
            "r_hat": r_hat,
            "tau_corr": tau,
            "elapsed_s": round(elapsed, 2),
        }
        history.append(row)

        ucb = e_site + 2.0 * sig_site
        rhat_ok = (not np.isfinite(r_hat)) or (r_hat <= 1.05)
        if np.isfinite(ucb) and rhat_ok and ucb < best_ucb:
            best_ucb = ucb
            best_e_site = e_site
            best_step = int(step)
            best_path.write_bytes(flax.serialization.to_bytes(vstate.variables))

        if step % args.log_every == 0 or step == args.n_steps - 1:
            print(
                f"step={step:4d} | E/site={e_site:+.6f} ± {sig_site:.5f} | "
                f"V={v_score:.4e} | Rhat={r_hat:.3f} | tau={tau:.2f} | t={elapsed:.1f}s",
                flush=True,
            )
        return True

    driver.run(n_iter=args.n_steps, callback=callback)
    last_path.write_bytes(flax.serialization.to_bytes(vstate.variables))
    if not best_path.exists():
        best_path.write_bytes(flax.serialization.to_bytes(vstate.variables))

    summary = {
        "instance_id": inst["instance_id"],
        "arch": args.arch,
        "n_sites": n_sites,
        "n_params": n_params,
        "n_steps": args.n_steps,
        "n_samples": args.n_samples,
        "best_energy_per_site": best_e_site,
        "best_ucb_per_site": best_ucb,
        "best_step": best_step,
        "final": history[-1] if history else None,
        "wall_seconds": round(time.perf_counter() - t0, 2),
        "history": history,
    }
    (out_dir / "metrics.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Done. Best E/site = {best_e_site:+.6f}. Saved to {out_dir}")


if __name__ == "__main__":
    main()
