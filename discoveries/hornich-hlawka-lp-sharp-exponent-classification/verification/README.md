# Verification

## Run

From the discovery directory, run `python3 verification/check.py`. Add `--control` for the short check invoked by the repository verifier. The full command has no time limit. The reference computation took over five minutes, exceeding the repository command timeout.

## Requirements

Use Python 3.9 or later, a writable verification directory, a POSIX C toolchain with GNU inline assembly and 128-bit integer support, pthreads and libm. The header targets AArch64 or x86-64 with SSE2. Use IEEE binary64, gradual underflow and working upward rounding. Keep the wrapper's compiler flags and disable fast math. The program starts twelve workers.

## What is checked

The wrapper compiles the C source and expects exit code one and a strictly negative interval for the perturbed exponent. The full run also requires a successful deterministic census, arithmetic tests, boundary constants, Hessian checks, 6,840 tasks, 38,891,628 boxes, maximum depth 35 and zero unresolved boxes. It checks the binary tree identity in the paper.

## How to inspect the evidence

Read `ia.h` for the rounding primitives and series bounds. In `verify_hh_bulk.c`, follow `main` through the boundary and curvature tests, then inspect `add_grid_tasks_a4` and `solve_task`. Compare the gradient intersection in `eval_Psi_ad5` with the product lemma in the paper. To inspect the raw calculation directly, run from this directory

```sh
cc -O2 -ffp-contract=off -pthread -o verify_hh_bulk verify_hh_bulk.c -lm
./verify_hh_bulk --deterministic
```

## Scope and limitations

Partial slab or bulk runs can report success for their selected tasks alone. The negative control exercises only the witness. A different census requires investigation even if all boxes close. Review the analytic inequalities, domain coverage, compiler assumptions and cited reduction separately.
