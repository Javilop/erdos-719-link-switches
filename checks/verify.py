"""Replay the direct checks and compare to the archived log."""
import os
from pathlib import Path
import subprocess
import sys


def main():
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later")
    here = Path(__file__).resolve().parent
    expected = (here / "counts.txt").read_text(encoding="utf-8")
    for seed in ("1", "32"):
        result = subprocess.run([sys.executable, "-B", str(here / "controls.py")],
                                env=dict(os.environ, PYTHONHASHSEED=seed),
                                cwd=here, text=True, capture_output=True)
        if result.returncode or result.stderr:
            raise SystemExit(result.stderr or f"exit status {result.returncode}")
        if result.stdout != expected:
            raise SystemExit("The record differs from counts.txt at seed " + seed)
    print(expected, end="")
    print("PASS. Matched the record twice.")


if __name__ == "__main__":
    main()
