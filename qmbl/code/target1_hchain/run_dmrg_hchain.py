"""Run block2 SZ-DMRG on a QMBL Gaussian-basis Hchain instance and export a dense JAX MPS."""

from __future__ import annotations

import argparse
import json
import pathlib
import sys
import tempfile
import time

import numpy as np


def extract_dense_mps(pymps, double_sign: float = 1.0) -> tuple[np.ndarray, list[int]]:
    """Convert a 1-dot pyblock2 SZ MPS into a zero-padded dense (N, 4, chi_max, chi_max) array.

    Local physical index convention:
      0: empty (N=0, 2*SZ=0)
      1: up    (N=1, 2*SZ=+1)
      2: down  (N=1, 2*SZ=-1)
      3: up+dn (N=2, 2*SZ=0)
    """
    n_sites = len(pymps.tensors)

    def phys_index(q) -> int:
        n, twos = int(q.n), int(q.twos)
        if n == 0 and twos == 0:
            return 0
        if n == 1 and twos == 1:
            return 1
        if n == 1 and twos == -1:
            return 2
        if n == 2 and twos == 0:
            return 3
        raise ValueError(f"Unexpected physical quantum number: {q}")

    # Collect bond quantum numbers and dimensions for bonds 0..n_sites
    bond_dims_map: list[dict[tuple[int, int, int], int]] = [{} for _ in range(n_sites + 1)]
    bond_dims_map[0][(0, 0, 0)] = 1
    bond_dims_map[n_sites][(0, 0, 0)] = 1

    def qkey(q) -> tuple[int, int, int]:
        return (int(q.n), int(q.twos), int(q.pg))

    for k, tensor in enumerate(pymps.tensors):
        for blk in tensor.blocks:
            if k == 0:
                q_p, q_r = blk.q_labels
                _, d_r = blk.reduced.shape
                bond_dims_map[1][qkey(q_r)] = d_r
            elif k == n_sites - 1:
                q_l, q_p = blk.q_labels
                d_l, _ = blk.reduced.shape
                bond_dims_map[n_sites - 1][qkey(q_l)] = d_l
            else:
                q_l, q_p, q_r = blk.q_labels
                d_l, _, d_r = blk.reduced.shape
                bond_dims_map[k][qkey(q_l)] = d_l
                bond_dims_map[k + 1][qkey(q_r)] = d_r

    bond_offsets: list[dict[tuple[int, int, int], tuple[int, int]]] = []
    bond_sizes: list[int] = []
    for k in range(n_sites + 1):
        offs = {}
        cur = 0
        for qk in sorted(bond_dims_map[k].keys()):
            d = bond_dims_map[k][qk]
            offs[qk] = (cur, cur + d)
            cur += d
        bond_offsets.append(offs)
        bond_sizes.append(cur)

    chi_max = max(bond_sizes)
    A = np.zeros((n_sites, 4, chi_max, chi_max), dtype=np.float64)

    for k, tensor in enumerate(pymps.tensors):
        for blk in tensor.blocks:
            if k == 0:
                q_p, q_r = blk.q_labels
                s = phys_index(q_p)
                r0, r1 = bond_offsets[1][qkey(q_r)]
                arr = blk.reduced.reshape(1, r1 - r0)
                if s == 3:
                    arr = arr * double_sign
                A[k, s, 0:1, r0:r1] = arr
            elif k == n_sites - 1:
                q_l, q_p = blk.q_labels
                s = phys_index(q_p)
                l0, l1 = bond_offsets[n_sites - 1][qkey(q_l)]
                arr = blk.reduced.reshape(l1 - l0, 1)
                if s == 3:
                    arr = arr * double_sign
                A[k, s, l0:l1, 0:1] = arr
            else:
                q_l, q_p, q_r = blk.q_labels
                s = phys_index(q_p)
                l0, l1 = bond_offsets[k][qkey(q_l)]
                r0, r1 = bond_offsets[k + 1][qkey(q_r)]
                arr = blk.reduced.reshape(l1 - l0, r1 - r0)
                if s == 3:
                    arr = arr * double_sign
                A[k, s, l0:l1, r0:r1] = arr

    return A, bond_sizes


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--instance-file", required=True)
    ap.add_argument("--verifier-dir", required=True)
    ap.add_argument("--bond-dims", default="32,64", help="Comma-separated bond dimension schedule")
    ap.add_argument("--n-sweeps", type=int, default=20)
    ap.add_argument("--threads", type=int, default=8)
    ap.add_argument("--double-sign", type=float, default=1.0)
    ap.add_argument("--out-npz", required=True)
    ap.add_argument("--out-meta", required=True)
    args = ap.parse_args()

    sys.path.insert(0, str(pathlib.Path(args.verifier_dir).resolve()))
    from qrec_verify import chem
    from pyblock2.algebra.io import MPSTools
    from pyblock2.driver.core import DMRGDriver, SymmetryTypes

    inst = json.loads(pathlib.Path(args.instance_file).read_text())
    p = chem.params(inst)
    ints = chem.integrals(inst)
    n_sites = ints["n_orb"]

    bdims = [int(x) for x in args.bond_dims.split(",") if x.strip()]
    # Build schedule: distribute sweeps across bond dims, then polish at final bond dim with noise=0
    schedule_bdims = []
    schedule_noises = []
    schedule_thrds = []
    per_stage = max(4, args.n_sweeps // (len(bdims) + 1))
    for i, m in enumerate(bdims):
        schedule_bdims.extend([m] * per_stage)
        noise = 1e-4 if i == 0 else 1e-5
        schedule_noises.extend([noise] * per_stage)
        schedule_thrds.extend([1e-10] * per_stage)
    # Final noise-free sweeps at max bond dim
    schedule_bdims.extend([bdims[-1]] * 6)
    schedule_noises.extend([0.0] * 6)
    schedule_thrds.extend([1e-12] * 6)
    total_sweeps = len(schedule_bdims)

    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory() as tmp:
        driver = DMRGDriver(scratch=tmp, symm_type=SymmetryTypes.SZ, n_threads=args.threads)
        driver.initialize_system(
            n_sites=n_sites,
            n_elec=p["n_up"] + p["n_dn"],
            spin=p["n_up"] - p["n_dn"],
        )
        mpo = driver.get_qc_mpo(h1e=ints["h"], g2e=ints["eri"], ecore=ints["e_nuc"], iprint=0)
        ket = driver.get_random_mps(tag="GS", bond_dim=bdims[0], nroots=1)
        energy = float(
            driver.dmrg(
                mpo,
                ket,
                n_sweeps=total_sweeps,
                bond_dims=schedule_bdims,
                noises=schedule_noises,
                thrds=schedule_thrds,
                iprint=1,
            )
        )
        ket = driver.adjust_mps(ket, dot=1)[0]
        pymps = MPSTools.from_block2(ket)
        A, bond_sizes = extract_dense_mps(pymps, double_sign=args.double_sign)
    dt = time.perf_counter() - t0

    out_npz = pathlib.Path(args.out_npz)
    out_npz.parent.mkdir(parents=True, exist_ok=True)
    np.savez(out_npz, A=A)

    meta = {
        "instance_id": inst["instance_id"],
        "n_sites": n_sites,
        "bond_dims_schedule": bdims,
        "actual_bond_sizes": bond_sizes,
        "chi_max": int(max(bond_sizes)),
        "tensor_shape": list(A.shape),
        "dmrg_energy_total": energy,
        "dmrg_energy_per_site": energy / n_sites,
        "double_sign": args.double_sign,
        "wall_seconds": round(dt, 3),
    }
    pathlib.Path(args.out_meta).write_text(json.dumps(meta, indent=2) + "\n")
    print(json.dumps(meta, indent=2))


if __name__ == "__main__":
    main()
