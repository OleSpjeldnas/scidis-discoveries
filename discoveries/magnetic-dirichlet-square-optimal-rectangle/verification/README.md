# Verification guide

## Run

From the repository root run the short plan check with

```sh
python3 tools/verify.py magnetic-dirichlet-square-optimal-rectangle
```

For a full run, start in the discovery directory with an activated Python environment and use a fresh output directory.

```sh
python3 -m pip install numpy==2.5.5 scipy==1.18.1 python-flint==0.9.0
out=$(mktemp -d) && echo "$out" && python3 verification/replay.py --jobs 4 --out "$out"
```

## Requirements

The plan check uses Python 3 and its standard library. The study replay used Python 3.14.4 on arm64 with the versions above. Allow up to 1.5 GB per large-field worker plus system overhead. Reduce the job count if needed. The study run took about 49 minutes. Use a Python environment whose packages remain available when environment variables beginning with PYTHON are removed.

## What is checked

The short check builds expected records from the task tables, treating each planned inequality as successful. It checks the moderate sector covers and matching constants, then checks the strong-field interval chains and the upper endpoint by a rational exponential series bound. Its expected counts are 198/2775 and 279/19898.

Full replay copies the listed programs to temporary storage, runs both drivers, checks coverage against their computed results and verifies that source files stayed unchanged. Require exit status zero and the final message `BOTH COMPUTATIONS CERTIFIED`.

## How to inspect the evidence

Examine `moderate_field.json` and `large_field.json` under the printed directory for intervals and `replay.json` for software versions and hashes. Compare `records` and `coverage` in the moderate driver with Sections 5–9 of its proof. Compare `plan` and `coverage` in the large driver with Sections 3–7 and Appendices A and B. Read [the addendum](addendum.md) alongside both proofs.

## Scope and limitations

The output tables describe accepted regions. Only running the numerical programs evaluates the bounds. Neither command checks the analytic implications, the library error assumptions or the fixed-perimeter deduction. The repository command alone cannot establish the theorem.
