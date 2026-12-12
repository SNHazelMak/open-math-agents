"""Check reduced PSD cones only after replaying original equations exactly."""
import argparse
import gzip
import json
from pathlib import Path
from time import process_time

from analysis.team_sdp_r9_lift import PREFIX, replay_original
from analysis.team_sdp_r7_bases import prep
from analysis.team_sdp_r7_gram import Q, np
from analysis.team_sdp_r7_orbits import Orbits
from analysis.team_sdp_r7_spectrum import evaluate, stencil
from analysis.team_sdp_r8_face import complements
from analysis.team_sdp_r8_verify import ENTRY_SCALE, integer_matrix, prove_pd


def negative_rayleigh(a, b, vec):
    u = np.array([round(float(z.real)*2**55) for z in vec], dtype=object)
    v = np.array([round(float(z.imag)*2**55) for z in vec], dtype=object)
    error = 2*sum(abs(u)+abs(v))**2
    top = u @ a @ u + v @ a @ v - 2*(u @ b @ v) + error
    return top, ENTRY_SCALE*(u @ u + v @ v)


def run(path):
    t = process_time()
    orbit = Orbits()
    path = Path(path)
    if not path.is_file() and path.suffix == ".json":
        path = path.with_suffix(".json.gz")
    data = json.loads(gzip.decompress(path.read_bytes()) if path.suffix == ".gz"
                      else path.read_bytes())
    aa, bb = (np.array(data[key], dtype=object) for key in ("rational", "radical"))
    den = data["denominator"]
    assert type(den) is int and den > 0 and all(type(c) is int for c in (*aa, *bb))
    assert aa.shape == bb.shape == (orbit.size,)
    assert aa[0] == den and bb[0] == 0
    replay_original(orbit, aa, bb)
    y = np.array([a/den for a in aa]) + np.sqrt(5.)*np.array([b/den for b in bb])
    sectors = prep()
    passed = rejected = 0
    for q in Q:
        for k, basis in complements(q, sectors):
            s = stencil(orbit, basis, k)
            try:
                scale, defect, lo_num, lo_den = prove_pd(s, y, aa, bb, den, k)
            except (AssertionError, np.linalg.LinAlgError) as error:
                eig, vec = np.linalg.eigh(evaluate(s, y))
                print(f"charge={q} sector={k} numerical min={eig[0]:.9g}; "
                      f"no certified positive margin: {type(error).__name__}: {error}",
                      flush=True)
                a, b = integer_matrix(s, aa, bb, den, k)
                top, bottom = negative_rayleigh(a, b, vec[:, 0])
                if top < 0:
                    rejected += 1
                    print(f"  exact negative Rayleigh quotient <= {top}/{bottom}", flush=True)
                continue
            passed += 1
            print(f"charge={q} sector={k} defect <= {defect}/{scale}; "
                  f"eigenvalue > {lo_num}/{lo_den}", flush=True)
    print(f"certified PD cones={passed}/15; certified non-PSD cones={rejected}/15; "
          f"CPU={process_time()-t:.3f}s", flush=True)
    assert passed == 15, "not a strict pinned certificate"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--candidate", default=PREFIX + "_candidate.json")
    run(parser.parse_args().candidate)
