#!/usr/bin/env python3
"""Fetch official PESPlib raw instances from TimPassLib and verify SHA-256 against raw.sha256.

Raw PESPlib .txt files are not redistributed in this package because upstream archives carry
no SPDX license header.
"""
from __future__ import annotations

import argparse
import hashlib
import tarfile
import tempfile
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RAW_SHA = ROOT / "verification" / "raw.sha256"
URLS = (
    ("set-01.tar.gz", "https://timpasslib.aalto.fi/data/pesplib/set-01.tar.gz", "f8fbb945a9933f93c206f4e633c0238341ae41c1ca16b281919fbb6a1d7328d8"),
    ("set-02.tar.gz", "https://timpasslib.aalto.fi/data/pesplib/set-02.tar.gz", "27100e366b14531df61171d17379e77a412d5852a8747e6140a8fa051509fe62"),
    ("set-03.tar.gz", "https://timpasslib.aalto.fi/data/pesplib/set-03.tar.gz", "df6118d26b28538c7f0a37bbd459a545139b2f8c7d4a2e1df417e28f43848996"),
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def load_expected() -> dict[str, str]:
    out = {}
    for line in RAW_SHA.read_text(encoding="utf-8").splitlines():
        if line.strip():
            h, name = line.split()
            out[name] = h
    return out


def verify_dir(data_dir: Path, expected: dict[str, str]) -> None:
    for name, exp in sorted(expected.items()):
        p = data_dir / name
        if not p.is_file():
            raise SystemExit(f"MISSING {p}")
        got = sha256_file(p)
        if got != exp:
            raise SystemExit(f"SHA256 MISMATCH {name}: expected {exp}, got {got}")
    print(f"OK verified {len(expected)} PESPlib raw files in {data_dir}")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--verify-only", action="store_true")
    args = ap.parse_args()
    expected = load_expected()
    if args.verify_only:
        verify_dir(args.out, expected)
        return 0
    args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="pesplib-fetch-") as tmp:
        td = Path(tmp)
        for fname, url, exp_tar in URLS:
            dst = td / fname
            urllib.request.urlretrieve(url, dst)
            got_tar = sha256_file(dst)
            if got_tar != exp_tar:
                raise SystemExit(f"TARBALL SHA256 MISMATCH {fname}: expected {exp_tar}, got {got_tar}")
            with tarfile.open(dst, "r:gz") as tf:
                for m in tf.getmembers():
                    if not m.isreg():
                        continue
                    base = Path(m.name).name
                    if base in expected:
                        with tf.extractfile(m) as src:
                            assert src is not None
                            (args.out / base).write_bytes(src.read())
    verify_dir(args.out, expected)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
