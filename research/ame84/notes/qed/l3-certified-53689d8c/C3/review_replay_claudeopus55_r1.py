"""Replay C3 scripts without overwriting the submitted witnesses or logs."""
import argparse
import contextlib
import os
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
OLD = HERE.parents[1] / "twisted-44-nogo-96644ba6"
ALE = HERE.parents[2] / "aletheia" / "36426e0b-0034-4477-afa5-8711502fdc9b"
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
            "BLIS_NUM_THREADS"):
    os.environ[var] = "1"
os.environ["PYTHONUNBUFFERED"] = "1"

import numpy as np


def replay(script, *args, main=True):
    print(f"=== {script.name} {' '.join(args)}", flush=True)
    sys.argv = [str(script), *args]
    old_path = sys.path[:]
    sys.path.insert(0, str(script.parent))
    try:
        return runpy.run_path(str(script), run_name="__main__" if main else "<convention-replay>")
    finally:
        sys.path[:] = old_path


def evidence():
    replay(OLD / "survey_checks.py")
    replay(OLD / "L3" / "transport_verify_r1.py")
    replay(ALE / "model.py")
    replay(OLD / "L3" / "chart_witnesses_claudeopus55_r1.py")
    cuts = [(0, 2, 4, 6), (0, 1, 2, 7), (0, 1, 2, 3)]
    legacy = replay(OLD / "L3" / "cutsubset_opt_claudeopus55_r1.py", main=False)
    obj = legacy["Obj"](-1j, cuts)
    rng = np.random.default_rng(13)
    x = rng.normal(size=2 * obj.n)
    c = x[:obj.n] + 1j * x[obj.n:]
    f, _ = obj.fg(x)
    assert abs(f - np.sum(obj.errs(c, cuts) ** 2)) < 1e-12
    print("Referenced legacy cut-convention code also matches direct cut-error evaluation.")
    replay(HERE / "c3_common_claudeopus55_r1.py")
    replay(HERE / "validate_claudeopus55_r1.py")
    replay(HERE / "witnesses_claudeopus55_r1.py")
    replay(HERE / "structure_claudeopus55_r1.py")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("exact", "random", "stationary", "witness"))
    parser.add_argument("args", nargs="*")
    opt = parser.parse_args()
    suffix = opt.mode + ("_" + "_".join(opt.args) if opt.args else "")
    fname = HERE / f"review_replay_{suffix}_claudeopus55_r1.out"
    save_original, savez_original, load_original = np.save, np.savez, np.load
    generated_witnesses = HERE / "review_witnesses_claudeopus55_r1.npz"
    np.save = lambda file, *a, **kw: print(f"Not overwriting submitted array {Path(file).name}")
    np.savez = lambda file, *a, **kw: savez_original(generated_witnesses, *a, **kw)

    def load(file, *a, **kw):
        if opt.mode != "random" and isinstance(file, Path) and file.name == "witnesses_claudeopus55_r1.npz":
            file = generated_witnesses
        return load_original(file, *a, **kw)

    np.load = load
    with fname.open("w", encoding="utf-8", buffering=1) as output, contextlib.redirect_stdout(output):
        print(f"Python {sys.version}; NumPy {np.__version__}; one BLAS thread")
        if opt.mode == "exact":
            evidence()
        elif opt.mode == "random":
            replay(HERE / "screen_claudeopus55_r1.py", "I0,E+0134+0136", "0", "1", "3", "100")
        elif opt.mode == "stationary":
            replay(HERE / "stationary_claudeopus55_r1.py")
        else:
            replay(HERE / "witness_screen_claudeopus55_r1.py", *opt.args)
    print(fname.name)


if __name__ == "__main__":
    main()
