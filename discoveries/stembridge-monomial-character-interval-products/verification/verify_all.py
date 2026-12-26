"""Exact finite checks of the formulas used in paper.md. They support the proof; they do not replace it."""
import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_cluster_steps  # noqa: E402
import verify_direct  # noqa: E402
import verify_embedding  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument("--out")
ap.add_argument("--negative-control", action="store_true", help="feed corrupted data to every verifier; exits 1 when all reject it, 0 otherwise")
args = ap.parse_args()

if args.negative_control:
    for mod in (verify_embedding, verify_direct, verify_cluster_steps):
        try:
            mod.run(corrupt=True)
        except AssertionError:
            print(f"{mod.__name__}: corrupted input rejected")
        else:
            print(f"{mod.__name__}: CORRUPTED INPUT ACCEPTED")
            sys.exit(0)
    sys.exit(1)

text = "\n".join(verify_embedding.run() + verify_direct.run() + verify_cluster_steps.run() + ["ALL CHECKS PASSED"]) + "\n"
if args.out:
    Path(args.out).parent.mkdir(parents=True, exist_ok=True)
    Path(args.out).write_text(text)
print(text, end="")
