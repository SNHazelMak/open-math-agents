"""Independent verification and sharing for the Quantum Agents-style team trial. Run from research/ame84.

  py -m engine.teams verify <team dir> --incumbent X --session S
  py -m engine.teams share <run dir>

`verify` rescores <team dir>/best_state.npy with engine.core (never with team code), snapshots it as
verified_s<S>.npy and writes verified_s<S>.json. `share` copies the best verified snapshot of the run to
<run dir>/shared_best.npy, the only cross-team state teams may load.
"""
import argparse
import hashlib
import json
import pathlib
import shutil

import numpy as np

from engine.core import Problem

HIT_TOL = 1e-9


def save(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2, allow_nan=False), encoding="utf-8")
    tmp.replace(path)


def verify(team_dir, incumbent, session):
    team_dir = pathlib.Path(team_dir)
    team_dir.mkdir(parents=True, exist_ok=True)
    out = team_dir / f"verified_s{session}.json"
    if out.exists():
        return json.loads(out.read_text(encoding="utf-8"))
    rec = {"team": team_dir.name, "session": session, "incumbent": incumbent}
    state = team_dir / "best_state.npy"
    if not state.exists():
        rec["status"] = "no_state"
    else:
        try:
            psi = np.load(state, allow_pickle=False)
        except (OSError, ValueError) as exc:
            psi, rec["status"] = None, f"unreadable: {type(exc).__name__}"
        if psi is not None:
            norm = float(np.linalg.norm(psi)) if np.all(np.isfinite(psi)) else 0.0
            if psi.shape != (4,) * 8 or norm == 0.0:
                rec["status"] = f"invalid: shape {psi.shape}, norm {norm}"
            else:
                psi = psi.astype(complex) / norm
                metrics = Problem(8, 4).metrics(psi)
                snap = team_dir / f"verified_s{session}.npy"
                np.save(snap, psi)
                rec.update(status="scored", max_err=metrics["max_err"], mean_err=metrics["mean_err"],
                           sha256=hashlib.sha256(snap.read_bytes()).hexdigest(),
                           beats_incumbent=metrics["max_err"] < incumbent - 1e-9,
                           hit=metrics["max_err"] < HIT_TOL)
                if rec["hit"]:
                    save(team_dir.parent / f"HIT-{team_dir.name}-s{session}.json", rec)
    save(out, rec)
    return rec


def share(run_dir):
    run_dir = pathlib.Path(run_dir)
    best = None
    for f in run_dir.glob("*/verified_s*.json"):
        rec = json.loads(f.read_text(encoding="utf-8"))
        if rec.get("status") == "scored" and (best is None or rec["max_err"] < best[0]["max_err"]):
            best = (rec, f)
    if best is None:
        return {"status": "none"}
    rec, f = best
    shutil.copyfile(f.with_suffix(".npy"), run_dir / "shared_best.npy")
    info = {**rec, "source": f.with_suffix(".npy").relative_to(run_dir).as_posix()}
    save(run_dir / "shared_best.json", info)
    return info


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    ops = parser.add_subparsers(dest="op", required=True)
    v = ops.add_parser("verify")
    v.add_argument("team_dir")
    v.add_argument("--incumbent", type=float, required=True)
    v.add_argument("--session", type=int, required=True)
    ops.add_parser("share").add_argument("run_dir")
    a = parser.parse_args()
    out = verify(a.team_dir, a.incumbent, a.session) if a.op == "verify" else share(a.run_dir)
    print(json.dumps(out))


if __name__ == "__main__":
    main()
