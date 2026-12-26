"""Run auxiliary finite checks with isolated random seeds."""
import subprocess
import sys
from pathlib import Path

for name in ("counts", "small_core", "window", "endgame", "endgame_constants"):
    subprocess.run([sys.executable, str(Path(__file__).with_name(f"check_{name}.py"))], check=True)
print("All five auxiliary checks completed.")
