"""Replay a cited C15 script using its archived inputs without overwriting them."""

import os
from pathlib import Path
import re
import runpy
import sys

for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[var] = "1"

import numpy as np


def summarize(folder):
    def log(name, suffix=""):
        return (folder / f"aletheia_c15-cubic-bridge_{name}{suffix}.out").read_text(
            encoding="utf-8")

    def without_timings(text):
        return [line for line in text.splitlines()
                if not line.startswith(("cpu so far", "total cpu"))]

    for name in ("certify", "certify2", "review1_interval"):
        assert without_timings(log(name)) == without_timings(log(name, ".review2"))
        print(f"{name}: replay equals archive apart from timings")
    assert not log("common", ".review2")

    for suffix in ("", ".review1", ".review2"):
        print(f"\n{suffix or 'archive'}")
        result = log("explore", suffix)
        starts = re.findall(r"^random #\d+\s+mu=0\s+tr s\^3=(\d+\.\d+)", result, re.M)
        assert starts and "SUMMARY" in result
        print(f"Uniform phase starts: {starts.count('0.9621467481')}/{len(starts)} at 0.9621467481")
        for name, prefixes in (
            ("explore", ("mu=", "total cpu")),
            ("explore2", ("random ascents:", "M1 (numerical)", "l3 minimisation:", "total cpu")),
            ("explore3", ("re-polished best:", "max over hops:", "Haar-flat starts:", "total cpu")),
        ):
            lines = [line for line in log(name, suffix).splitlines()
                     if line.startswith(prefixes)]
            assert any(line.startswith("total cpu") for line in lines)
            print(name, *lines, sep="\n  ")


def main():
    named = ("common", "certify", "certify2", "review1_interval",
             "explore", "explore2", "explore3")
    name, = sys.argv[1:]
    folder = Path(__file__).resolve().parent
    if name == "summary":
        summarize(folder)
        return
    if name not in named:
        raise ValueError(name)
    stem = f"aletheia_c15-cubic-bridge_{name}"
    sys.path.insert(0, str(folder))
    original_save = np.save

    def checked_save(path, data, *args, **kwargs):
        path = Path(path)
        archived = np.load(path, allow_pickle=False)
        current = np.asarray(data)
        print(f"{path.name}: kept archive; replay shape={current.shape}, "
              f"bitwise match={archived.tobytes() == current.tobytes()}", flush=True)

    with (folder / f"{stem}.review2.out").open("w", encoding="utf-8") as log:
        old_stdout = sys.stdout
        sys.stdout = log
        np.save = checked_save
        try:
            runpy.run_path(str(folder / f"{stem}.py"), run_name="__main__")
        finally:
            np.save = original_save
            sys.stdout = old_stdout


if __name__ == "__main__":
    main()
