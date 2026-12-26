## Run

From this discovery directory run `python3 -I verification/replay.py`. The last line must be `all PROVED` and the exit status zero.

The repository runs five required commands. Append `scripts` to the replay command for the Python checks or append one of `0`, `1`, `2`, `3` for a single quarter and its controls. Each command ends with its argument followed by `PROVED` on success. All five must pass for C1.

## Requirements

Use Python 3 with python-flint 0.9.0 installed in the active environment, clang++ with C++17 and pthreads, and a writable temporary directory. The driver compiles with -O2 and -ffp-contract=off. Each quarter of the cover uses ten threads with a 270 second internal limit. The repository verifier gives each command 300 seconds including compilation.

## What is checked

The spectrum script uses octagon and Barta bounds. The dual script uses exact Sturm tests and rejects gap 3.8. The period, tail and local scripts verify the period representative, Fourier errors and deformation estimates. The cover tests the reduced region and checks all counters.

## How to inspect the evidence

Compare script output with the numbered proof parts in paper.md. Inspect eigenfunction.json, correctors.json and dual_certificate.json alongside their readers. Run `python3 -I verification/verify_local.py -v` for the displacement. The cover prints counts on standard error. The two control margins must be positive then negative.

## Scope and limitations

IEEE binary64 arithmetic without contraction is assumed. The small-argument sign of the fourth Bessel function follows from its alternating series up to 4.4. The script checks the remaining interval through 5.51. The analytic reductions and quoted theorems require separate review.
