# Verification

## Run

From the discovery directory, run the short auxiliary check with `python3 verification/check.py`. To regenerate the entire certificate, run

```sh
python3 verification/replay.py --jobs 6 --out replayed.json \
  --expected-sha256-hex ead98ea2bbc9330f7f39b4daf11cfbd6f94f2ff60bf97a447fdda39f826aad5a
cmp artifacts/certificate.json replayed.json
```

## Requirements

Python 3.9 or later with its standard library, a POSIX environment with thread CPU clocks and a C++17 compiler named `c++` are sufficient for replay. The compiler must respect `-O3 -ffp-contract=off` and the paper's arithmetic assumptions. The study used about 21,873 CPU seconds. Adjust the positive job count to available cores.

## What is checked

The short check compares the archive digest, all eight C++ source hashes and the leaf total. It compiles the program and checks the square, subroots 0 through 7 and the binary tree counts. The full command checks every offset modulo 32 with one worker per process. Each must exit successfully and certify the square and its expected 499 or 500 subroots. The final digest covers the counts, source hashes and stride output hashes. Expect `COVER CERTIFIED` and a silent comparison.

## How to inspect the evidence

Follow `main.cpp` from root initialization to subdivision and classification. Compare `geo.h` and `jet.h` with the Cheeger and slice bounds, `cell.h` and `fe.h` with the residual test, and `square.h` with the Taylor argument. Inspect `iv.h` and `dd.h` for rounding. The optional symbolic check `python3 verification/discriminant_identity.py` uses SymPy and should print `residual: 0`. The two auxiliary C++ tests probe interval radii and nonfinite inputs.

## Scope and limitations

The study certificate had SHA-256 `9e59e8c97676d8324783969779f8a160531f5144a2664c55339f347450b2c127`. Only source hashes for `cell.h`, `geo.h` and `main.cpp` changed for the public identifier rename. Compiler-dependent heuristic choices may change the subdivision and fail the digest comparison. Investigate any mismatch. Never rely on the standalone binary's success line with zero workers. Neither replay checks the written deductions.
