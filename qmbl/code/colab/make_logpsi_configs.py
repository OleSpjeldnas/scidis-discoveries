#!/usr/bin/env python3
"""Generate a valid (x, logpsi) .npz file for `op_verify.py logpsi-check`."""
import argparse
import importlib.util
import json
import pathlib
import sys

import jax
import jax.numpy as jnp
import numpy as np


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--instance-file", required=True)
    ap.add_argument("--verifier-dir", required=True)
    ap.add_argument("--state", required=True, help="e.g. flax:path/to/models.py:build_model or jax:path/to/mps_jax.py:build")
    ap.add_argument("--params", required=True)
    ap.add_argument("--n-configs", type=int, default=64)
    ap.add_argument("--seed", type=int, default=12345)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    sys.path.insert(0, str(pathlib.Path(args.verifier_dir).resolve()))
    from qrec_verify import external as EX
    from qrec_verify import hamiltonians as H
    from qrec_verify import tj as TJ

    inst = json.loads(pathlib.Path(args.instance_file).read_text(encoding="utf-8"))
    system = H.build(inst)
    key = jax.random.PRNGKey(args.seed)
    st = EX.load_state(args.state, args.params, inst)
    try:
        xs, lps = [], []
        attempts = 0
        while sum(len(a) for a in xs) < args.n_configs and attempts < 20:
            key, sub = jax.random.split(key)
            if inst.get("model") == "tJ":
                cand = np.asarray(
                    TJ.random_configurations(
                        sub,
                        system.n_sites,
                        system.meta["n_up"],
                        system.meta["n_dn"],
                        args.n_configs * 4,
                    ),
                    dtype=np.int8,
                )
            else:
                cand = np.asarray(
                    system.hilbert.random_state(sub, size=args.n_configs * 4, dtype=np.int8),
                    dtype=np.int8,
                )
            lp_cand = np.asarray(st.model.apply(st.variables, jnp.asarray(cand)))
            ok = np.isfinite(np.real(lp_cand)) & np.isfinite(np.imag(lp_cand))
            if np.any(ok):
                xs.append(cand[ok])
                lps.append(lp_cand[ok])
            attempts += 1
        x = np.concatenate(xs, axis=0)[: args.n_configs]
        lp = np.concatenate(lps, axis=0)[: args.n_configs]
    finally:
        st.close()

    out = pathlib.Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    np.savez(out, x=x, logpsi=lp)
    print(f"[make_logpsi_configs] saved {len(x)} configs to {out} (shape={x.shape}, dtype={lp.dtype})")


if __name__ == "__main__":
    main()
