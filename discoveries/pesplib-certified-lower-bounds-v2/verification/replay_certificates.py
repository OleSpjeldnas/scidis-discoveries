#!/usr/bin/env python3
"""Download or verify the pinned PESPlib v2 certificate archive and replay all 22 checks.

Features:
  - Safe HTTPS-only download (rejects non-HTTPS URLs and redirects) with exact byte-size
    and SHA-256 verification against the pinned release metadata.
  - Offline mode via --certificates-archive, --pesplib-data-dir, and --verification-cpp.
  - Fail-closed tar.gz extraction restricted to the exact 66 certificate/solution files
    listed in results/certificates_manifest.tsv (no symlinks, dirs, traversal, duplicates,
    extra entries, or size/SHA-256 mismatches).
  - Exact integer replay using verification/checker_v2.py (lb and ub) plus the official
    PESPlib verification.cpp compiled with -std=c++98, with bounded concurrency (--jobs).
  - Reconciles every instance against results/summary_22.tsv and removes temporary
    extractions automatically on exit (unless --keep-temp is passed).
"""
from __future__ import annotations

import argparse
import concurrent.futures
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.parse
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SUMMARY_TSV = ROOT / "results" / "summary_22.tsv"
MANIFEST_TSV = ROOT / "results" / "certificates_manifest.tsv"
RAW_SHA_FILE = ROOT / "verification" / "raw.sha256"
CHECKER_PY = ROOT / "verification" / "checker_v2.py"
FETCH_PESPLIB_PY = ROOT / "verification" / "fetch_pesplib.py"

RELEASE_URL = (
    "https://github.com/OleSpjeldnas/scidis-discoveries/releases/download/"
    "pesplib-certificates-v2/certificates.tar.gz"
)
ARCHIVE_SIZE_BYTES = 777048568
ARCHIVE_SHA256 = "ae3d74baad065f8496b4a7aa7d5400355792528ac43a8d5be67a43a0a1ca5bce"

VERIFICATION_CPP_URL = "https://timpasslib.aalto.fi/data/verification.cpp"
VERIFICATION_CPP_SHA256 = (
    "7f126918a188ec58f89af092b4b3ac3b74d3b82d3e60b8cba92ab585c1230c8b"
)

ALLOWED_CERT_FILES = frozenset({"cert.bin", "cert.json", "sol.txt"})
CHUNK_SIZE = 1 << 20
LB_RE = re.compile(
    r"^LB_CERTIFIED (\d+) sha256 ([0-9a-f]{64}) clusters (\d+) copies (\d+) virt_pairs (\d+)$",
    re.M,
)
UB_RE = re.compile(r"^UB_VERIFIED (\d+) sha256 ([0-9a-f]{64})$", re.M)
OBJ_RE = re.compile(r"Objective is (\d+)")


class HTTPSOnlyRedirectHandler(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        parsed = urllib.parse.urlparse(newurl)
        if parsed.scheme != "https":
            raise ValueError(f"Refusing non-HTTPS redirect to {newurl!r}")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while chunk := f.read(CHUNK_SIZE):
            h.update(chunk)
    return h.hexdigest()


def ensure_regular_file(path: Path, label: str) -> None:
    if path.is_symlink() or not path.is_file():
        raise SystemExit(f"REJECT {label} must be a regular non-symlink file: {path}")


def download_https_checked(
    url: str,
    dest: Path,
    expected_sha256: str,
    expected_size: int | None = None,
    max_bytes: int | None = None,
) -> Path:
    parsed = urllib.parse.urlparse(url)
    if parsed.scheme != "https":
        raise SystemExit(f"REJECT non-HTTPS download URL: {url}")
    limit = expected_size if expected_size is not None else max_bytes
    opener = urllib.request.build_opener(HTTPSOnlyRedirectHandler())
    req = urllib.request.Request(url, headers={"User-Agent": "pesplib-cert-replay/1.0"})
    tmp = dest.with_suffix(dest.suffix + ".part")
    h = hashlib.sha256()
    written = 0
    try:
        with opener.open(req, timeout=120) as resp, tmp.open("wb") as out:
            final_scheme = urllib.parse.urlparse(resp.geturl()).scheme
            if final_scheme != "https":
                raise SystemExit(f"REJECT non-HTTPS final URL: {resp.geturl()}")
            while chunk := resp.read(CHUNK_SIZE):
                written += len(chunk)
                if limit is not None and written > limit:
                    raise SystemExit(f"REJECT download exceeded limit ({limit} B): {url}")
                h.update(chunk)
                out.write(chunk)
        if expected_size is not None and written != expected_size:
            raise SystemExit(
                f"REJECT download size mismatch for {url}: expected {expected_size}, got {written}"
            )
        got = h.hexdigest()
        if got != expected_sha256:
            raise SystemExit(
                f"REJECT download SHA-256 mismatch for {url}: expected {expected_sha256}, got {got}"
            )
        os.replace(tmp, dest)
    except Exception:
        if tmp.exists():
            tmp.unlink()
        raise
    return dest


def load_manifest() -> dict[str, tuple[int, str]]:
    expected: dict[str, tuple[int, str]] = {}
    with MANIFEST_TSV.open("r", encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            if row["file"] not in ALLOWED_CERT_FILES:
                continue
            rel = f"{row['split']}/{row['instance']}/{row['file']}"
            if rel in expected:
                raise SystemExit(f"REJECT duplicate manifest entry: {rel}")
            expected[rel] = (int(row["size_bytes"]), row["sha256"])
    if len(expected) != 66:
        raise SystemExit(f"REJECT expected 66 cert/sol manifest entries, got {len(expected)}")
    return expected


def load_summary_rows() -> list[dict[str, str]]:
    with SUMMARY_TSV.open("r", encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    if len(rows) != 22:
        raise SystemExit(f"REJECT expected 22 summary rows, got {len(rows)}")
    return rows


def load_raw_hashes() -> dict[str, str]:
    out: dict[str, str] = {}
    for line in RAW_SHA_FILE.read_text(encoding="utf-8").splitlines():
        if line.strip():
            h, name = line.split()
            out[name.removesuffix(".txt")] = h
    if len(out) != 22:
        raise SystemExit(f"REJECT expected 22 raw hashes, got {len(out)}")
    return out


def verify_and_extract_archive(
    archive_path: Path, extract_root: Path, expected: dict[str, tuple[int, str]]
) -> None:
    ensure_regular_file(archive_path, "certificates archive")
    size = archive_path.stat().st_size
    if size != ARCHIVE_SIZE_BYTES:
        raise SystemExit(
            f"REJECT archive size mismatch: expected {ARCHIVE_SIZE_BYTES}, got {size}"
        )
    got_sha = sha256_file(archive_path)
    if got_sha != ARCHIVE_SHA256:
        raise SystemExit(
            f"REJECT archive SHA-256 mismatch: expected {ARCHIVE_SHA256}, got {got_sha}"
        )

    root_resolved = extract_root.resolve()
    seen: set[str] = set()
    seen_fold: set[str] = set()
    with tarfile.open(archive_path, mode="r:gz") as tf:
        for m in tf.getmembers():
            name = m.name
            if not m.isreg():
                raise SystemExit(f"REJECT non-regular tar member: {name!r}")
            if not name or name.startswith("/") or "\\" in name or "\x00" in name:
                raise SystemExit(f"REJECT unsafe tar member path: {name!r}")
            parts = name.split("/")
            if any(p in ("", ".", "..") for p in parts):
                raise SystemExit(f"REJECT invalid tar member path segment: {name!r}")
            key_fold = name.casefold()
            if name in seen or key_fold in seen_fold:
                raise SystemExit(f"REJECT duplicate tar member: {name!r}")
            if name not in expected:
                raise SystemExit(f"REJECT unexpected tar member: {name!r}")
            exp_sz, exp_sha = expected[name]
            if m.size != exp_sz:
                raise SystemExit(
                    f"REJECT size mismatch in tar header for {name}: expected {exp_sz}, got {m.size}"
                )
            dest = root_resolved.joinpath(*parts)
            if not dest.resolve().is_relative_to(root_resolved):
                raise SystemExit(f"REJECT escaping tar path: {name!r}")
            dest.parent.mkdir(parents=True, exist_ok=True)
            src = tf.extractfile(m)
            if src is None:
                raise SystemExit(f"REJECT unreadable tar member: {name!r}")
            h = hashlib.sha256()
            written = 0
            with src, dest.open("wb") as out:
                while chunk := src.read(CHUNK_SIZE):
                    written += len(chunk)
                    if written > exp_sz:
                        raise SystemExit(f"REJECT tar member exceeded size: {name}")
                    h.update(chunk)
                    out.write(chunk)
            if written != exp_sz:
                raise SystemExit(
                    f"REJECT truncated tar member {name}: expected {exp_sz}, got {written}"
                )
            if h.hexdigest() != exp_sha:
                raise SystemExit(
                    f"REJECT extracted SHA-256 mismatch for {name}: expected {exp_sha}, got {h.hexdigest()}"
                )
            seen.add(name)
            seen_fold.add(key_fold)

    missing = sorted(set(expected) - seen)
    if missing:
        raise SystemExit(f"REJECT missing archive members ({len(missing)}): {missing[:5]}")


def prepare_verification_bin(
    verif_cpp_arg: Path | None, cxx: str, work_dir: Path
) -> Path:
    if verif_cpp_arg is not None:
        ensure_regular_file(verif_cpp_arg, "verification.cpp")
        got = sha256_file(verif_cpp_arg)
        if got != VERIFICATION_CPP_SHA256:
            raise SystemExit(
                f"REJECT verification.cpp SHA-256 mismatch: expected {VERIFICATION_CPP_SHA256}, got {got}"
            )
        src = verif_cpp_arg
    else:
        src = download_https_checked(
            VERIFICATION_CPP_URL,
            work_dir / "verification.cpp",
            expected_sha256=VERIFICATION_CPP_SHA256,
            max_bytes=1 << 20,
        )
    out_bin = work_dir / "verification"
    res = subprocess.run(
        [cxx, "-O2", "-std=c++98", str(src), "-o", str(out_bin)],
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        raise SystemExit(f"REJECT failed to compile verification.cpp:\n{res.stderr}")
    return out_bin


def verify_one(
    row: dict[str, str],
    raw_dir: Path,
    raw_sha: str,
    extract_root: Path,
    checker_py: str,
    verif_bin: Path,
) -> dict[str, object]:
    split = row["split"]
    inst = row["instance"]
    raw_path = raw_dir / f"{inst}.txt"
    c_json = extract_root / split / inst / "cert.json"
    c_bin = extract_root / split / inst / "cert.bin"
    sol = extract_root / split / inst / "sol.txt"

    lb_proc = subprocess.run(
        [checker_py, "-I", str(CHECKER_PY), "lb", str(raw_path), str(c_json), str(c_bin), raw_sha],
        capture_output=True,
        text=True,
        check=False,
    )
    if lb_proc.returncode != 0:
        raise RuntimeError(f"{inst}: checker_v2 lb failed (rc={lb_proc.returncode}): {lb_proc.stderr}{lb_proc.stdout}")
    m_lb = LB_RE.search(lb_proc.stdout)
    if not m_lb:
        raise RuntimeError(f"{inst}: unexpected checker_v2 lb output: {lb_proc.stdout!r}")
    check_lb = int(m_lb.group(1))
    got_lb_sha = m_lb.group(2)
    clusters = int(m_lb.group(3))
    copies = int(m_lb.group(4))
    virt_pairs = int(m_lb.group(5))

    ub_proc = subprocess.run(
        [checker_py, "-I", str(CHECKER_PY), "ub", str(raw_path), str(sol), raw_sha],
        capture_output=True,
        text=True,
        check=False,
    )
    if ub_proc.returncode != 0:
        raise RuntimeError(f"{inst}: checker_v2 ub failed (rc={ub_proc.returncode}): {ub_proc.stderr}{ub_proc.stdout}")
    m_ub = UB_RE.search(ub_proc.stdout)
    if not m_ub:
        raise RuntimeError(f"{inst}: unexpected checker_v2 ub output: {ub_proc.stdout!r}")
    check_ub = int(m_ub.group(1))
    got_ub_sha = m_ub.group(2)

    ver_proc = subprocess.run(
        [str(verif_bin), str(raw_path), str(sol)],
        capture_output=True,
        text=False,
        check=False,
    )
    if ver_proc.returncode != 0:
        raise RuntimeError(f"{inst}: official verification failed (rc={ver_proc.returncode})")
    ver_text = ver_proc.stdout.decode("utf-8", errors="replace").replace("%", "\n")
    ver_feasible = "Timetable is feasible." in ver_text
    m_obj = OBJ_RE.findall(ver_text)
    if not ver_feasible or not m_obj:
        raise RuntimeError(f"{inst}: official verification did not confirm feasibility/objective")
    ver_ub = int(m_obj[-1])

    exp_lb = int(row["v2_lb"])
    exp_ub = int(row["v2_ub"])
    exp_clusters = int(row["clusters"])
    exp_copies = int(row["copies"])
    exp_virt = int(row["virt_pairs"])

    if got_lb_sha != raw_sha or got_ub_sha != raw_sha:
        raise RuntimeError(f"{inst}: raw SHA mismatch in checker output")
    if check_lb != exp_lb:
        raise RuntimeError(f"{inst}: LB mismatch got={check_lb} expected={exp_lb}")
    if check_ub != exp_ub or ver_ub != exp_ub:
        raise RuntimeError(
            f"{inst}: UB mismatch checker={check_ub} official={ver_ub} expected={exp_ub}"
        )
    if check_lb > check_ub:
        raise RuntimeError(f"{inst}: unsound bound LB={check_lb} > UB={check_ub}")
    if (clusters, copies, virt_pairs) != (exp_clusters, exp_copies, exp_virt):
        raise RuntimeError(
            f"{inst}: certificate stats mismatch got={(clusters, copies, virt_pairs)} "
            f"expected={(exp_clusters, exp_copies, exp_virt)}"
        )

    return {
        "split": split,
        "instance": inst,
        "lb": check_lb,
        "ub": check_ub,
        "official_ver_ub": ver_ub,
        "official_feasible": ver_feasible,
        "clusters": clusters,
        "copies": copies,
        "virt_pairs": virt_pairs,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--certificates-archive",
        type=Path,
        help="Offline path to certificates.tar.gz (skips download; still verifies size and SHA-256).",
    )
    ap.add_argument(
        "--pesplib-data-dir",
        type=Path,
        help="Offline directory with official PESPlib .txt files (verified against verification/raw.sha256).",
    )
    ap.add_argument(
        "--verification-cpp",
        type=Path,
        help="Offline path to official PESPlib verification.cpp (verified by SHA-256).",
    )
    ap.add_argument(
        "--checker-python",
        default=sys.executable,
        help="Python interpreter with NumPy installed for verification/checker_v2.py.",
    )
    ap.add_argument(
        "--cxx",
        default=shutil.which("clang++") or shutil.which("g++") or "",
        help="C++ compiler used to build official verification.cpp with -std=c++98.",
    )
    ap.add_argument(
        "--jobs",
        type=int,
        default=min(4, os.cpu_count() or 1),
        help="Maximum concurrent instance replays (default: min(4, cpu_count)).",
    )
    ap.add_argument(
        "--splits",
        nargs="+",
        choices=("dev_2", "fresh_12", "v1_attempted_8"),
        help="Optional subset of immutable archive subdirectory names in certificates.tar.gz to replay (default: all 22 instances).",
    )
    ap.add_argument(
        "--instances",
        nargs="+",
        help="Optional subset of instance names to replay (default: all 22).",
    )
    ap.add_argument(
        "--json-out",
        type=Path,
        help="Optional path to write JSON verification receipt.",
    )
    ap.add_argument(
        "--keep-temp",
        action="store_true",
        help="Keep temporary extraction directory for debugging.",
    )
    args = ap.parse_args(argv)

    if args.jobs < 1:
        raise SystemExit("REJECT --jobs must be >= 1")
    if not args.cxx:
        raise SystemExit("REJECT no C++ compiler found (pass --cxx)")

    # Verify checker_python can import numpy before spending time extracting.
    np_check = subprocess.run(
        [args.checker_python, "-I", "-c", "import numpy"],
        capture_output=True,
        text=True,
        check=False,
    )
    if np_check.returncode != 0:
        raise SystemExit(
            f"REJECT --checker-python ({args.checker_python}) lacks numpy; pass a Python with numpy."
        )

    expected_manifest = load_manifest()
    rows = load_summary_rows()
    raw_shas = load_raw_hashes()

    selected = rows
    if args.splits:
        allowed_splits = set(args.splits)
        selected = [r for r in selected if r["split"] in allowed_splits]
    if args.instances:
        allowed_insts = set(args.instances)
        known = {r["instance"] for r in rows}
        unknown = sorted(allowed_insts - known)
        if unknown:
            raise SystemExit(f"REJECT unknown instance(s): {unknown}")
        selected = [r for r in selected if r["instance"] in allowed_insts]
    if not selected:
        raise SystemExit("REJECT no instances selected")

    tmp_path_obj = Path(tempfile.mkdtemp(prefix="pesplib-replay-"))
    try:
        if args.certificates_archive is not None:
            archive_path = args.certificates_archive
        else:
            archive_path = download_https_checked(
                RELEASE_URL,
                tmp_path_obj / "certificates.tar.gz",
                expected_sha256=ARCHIVE_SHA256,
                expected_size=ARCHIVE_SIZE_BYTES,
            )

        extract_root = tmp_path_obj / "certs"
        verify_and_extract_archive(archive_path, extract_root, expected_manifest)
        print(
            f"OK verified and extracted 66 files from {archive_path.name} "
            f"(bytes={ARCHIVE_SIZE_BYTES}, sha256={ARCHIVE_SHA256})"
        )

        if args.pesplib_data_dir is not None:
            raw_dir = args.pesplib_data_dir
            fetch_cmd = [
                sys.executable,
                str(FETCH_PESPLIB_PY),
                "--out",
                str(raw_dir),
                "--verify-only",
            ]
        else:
            raw_dir = tmp_path_obj / "pesplib_raw"
            fetch_cmd = [sys.executable, str(FETCH_PESPLIB_PY), "--out", str(raw_dir)]
        fres = subprocess.run(fetch_cmd, capture_output=True, text=True, check=False)
        if fres.returncode != 0:
            raise SystemExit(f"REJECT raw PESPlib verification failed:\n{fres.stderr}{fres.stdout}")
        print(fres.stdout.strip())

        verif_bin = prepare_verification_bin(args.verification_cpp, args.cxx, tmp_path_obj)
        print(f"OK compiled official verification.cpp (sha256={VERIFICATION_CPP_SHA256})")

        results: list[dict[str, object]] = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futs = {
                pool.submit(
                    verify_one,
                    r,
                    raw_dir,
                    raw_shas[r["instance"]],
                    extract_root,
                    args.checker_python,
                    verif_bin,
                ): r["instance"]
                for r in selected
            }
            for fut in concurrent.futures.as_completed(futs):
                res = fut.result()
                results.append(res)
                print(
                    f"OK {res['split']}/{res['instance']} lb={res['lb']} ub={res['ub']} "
                    f"ver_ub={res['official_ver_ub']} clusters={res['clusters']} "
                    f"copies={res['copies']} virt_pairs={res['virt_pairs']}",
                    flush=True,
                )

        results.sort(key=lambda x: (str(x["split"]), str(x["instance"])))
        summary = {
            "status": "PASS",
            "archive_url": RELEASE_URL,
            "archive_size_bytes": ARCHIVE_SIZE_BYTES,
            "archive_sha256": ARCHIVE_SHA256,
            "verification_cpp_sha256": VERIFICATION_CPP_SHA256,
            "verified_instances": len(results),
            "jobs": args.jobs,
            "instances": results,
        }
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(f"REPLAY_OK verified={len(results)}/{len(selected)}")
        return 0
    finally:
        if args.keep_temp:
            print(f"KEPT temp dir: {tmp_path_obj}")
        else:
            shutil.rmtree(tmp_path_obj, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
