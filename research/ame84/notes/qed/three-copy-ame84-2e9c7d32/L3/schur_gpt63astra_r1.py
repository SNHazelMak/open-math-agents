"""Replay the small witness with the project's separate Schur-complement checker."""

from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Assertions required; do not use -O")
baseline = run_path(str(Path(__file__).resolve().parents[1] / "check_baseline.py"))
baseline["check_trial"](8, 4, b"5 19 13 1")
