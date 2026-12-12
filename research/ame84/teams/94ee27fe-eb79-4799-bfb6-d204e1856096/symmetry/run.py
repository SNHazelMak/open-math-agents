"""Driver: descend inside V(pi, D, mu) from a seed; saves best state and a jsonl log.

usage: python run.py TAG BUDGET_S SEED_KIND [rng]
  TAG selects a twist from TWISTS below; SEED_KIND in {inc, rand, graph}.
"""
import json
import sys
import time
import numpy as np
from twist import *
import opt

w12 = lambda *k: np.exp(2j * np.pi * np.array(k) / 12)
TWISTS = {
    # h6 = (0 3 7 2 5 1)(4 6); fitted twist of the incumbent (seed_inc.out): Z2-type on the 6-cycle, omega-type on the 2-cycle
    "h6_fit": (H6, [H6], None),
}


def main():
    tag, budget, kind = sys.argv[1], float(sys.argv[2]), sys.argv[3]
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    rng = np.random.default_rng(seed)
    logf = open(f"log_{tag}_{kind}_{seed}.jsonl", "w")

    def log(d):
        d["t"] = round(time.time() - t0, 1)
        logf.write(json.dumps(d) + "\n")
        logf.flush()
        print(d, flush=True)

    t0 = time.time()
    if tag == "h6_fit":
        z = np.load("seed_inc_h6.npz")
        rd = {int(s): np.exp(2j * np.pi * k / 12) for s, k in zip(z["sites"], z["k"])}
        mu = np.exp(2j * np.pi * int(z["mu_k"]) / 72)
        pi, gens = H6, [H6]
    else:
        spec = json.loads(tag.split("@", 1)[1]) if "@" in tag else None
        pi = {"h6": H6, "g3": G3}[spec["pi"]]
        gens = [pi]
        rd = {int(s): np.exp(2j * np.pi * np.array(k) / 12) for s, k in spec["D"].items()}
        mu = np.exp(2j * np.pi * spec["mu"] / 72)
    orb = Orbits(pi, rd)
    sp = orb.subspace(mu)
    log({"tag": tag, "dim": sp.dim, "lemma11_fail": len(lemma11_violations(pi, rd, mu))})
    if kind == "inc":
        c0 = np.load("seed_inc_h6.npz")["c"]
    elif kind == "rand":
        c0 = rng.normal(size=sp.dim) + 1j * rng.normal(size=sp.dim)
    elif kind == "graph":
        sys.path.insert(0, ROOT)
        from strategies.r4s2 import _Graph
        g = _Graph(PB, "field", 4)
        edges = rng.integers(4, size=len(g.a), dtype=np.uint8)
        psi = g.state(edges).ravel()
        c0 = sp.reduce(psi)
    elif kind.startswith("file:"):
        c0 = sp.reduce(np.load(kind[5:]).ravel())
    c, e = opt.run(sp, gens, c0, budget, log)
    psi = sp.expand(c)
    me = PB.metrics(psi.reshape(SHAPE))["max_err"]
    log({"final_core_max_err": me, "T_residual": float(np.linalg.norm(sp.T(psi) - sp.mu * psi))})
    np.save(f"state_{tag if '@' not in tag else 'spec'}_{kind.replace(':', '_').replace('/', '_').replace(chr(92), '_')}_{seed}.npy",
            psi.reshape(SHAPE))


if __name__ == "__main__":
    main()
