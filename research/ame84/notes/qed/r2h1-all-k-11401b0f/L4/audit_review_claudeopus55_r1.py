"""Independent exact checks of both rooted witnesses and the LP class transform."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import os
from pathlib import Path

import numpy as np


HERE = Path(__file__).resolve().parent
REPLAY = HERE / "replay_claudeopus55_r1"
MODEL = "rooted_model_R5_claudeopus55_r1.npy"


def audit_rooted(path):
    a = np.load(path, allow_pickle=False)
    assert a.ndim == 2 and a.shape[1] == 8
    assert np.issubdtype(a.dtype, np.integer) and np.all((0 <= a) & (a < 4))
    words = [tuple(map(int, row)) for row in a]
    weights = Counter(sum(c != 0 for c in w) for w in words)
    assert weights[0] == 1 and max(weights) <= 5
    for sites in combinations(range(8), 6):
        assert len({tuple(w[i] for i in sites) for w in words}) == len(words)
    fibre_patterns = [(0,) * 4] + [
        tuple(c if i == j else 0 for i in range(4))
        for j in range(4) for c in range(1, 4)
    ]
    count = 0
    for sites in combinations(range(8), 4):
        seen = Counter(tuple(w[i] for i in sites) for w in words)
        assert all(seen[p] == 3 for p in fibre_patterns)
        count += len(fibre_patterns)
    print(f"{path.parent.name}: {dict(sorted(weights.items()))}; {count} fibres; "
          f"alphabet, shape, root, distances and balance OK; sha256={sha256(path.read_bytes()).hexdigest()}")


for model in (HERE / MODEL, REPLAY / MODEL):
    audit_rooted(model)

os.environ["LP_N"] = "2"
import flat_lp_claudeopus55_r1 as lp


# A qubit Pauli is (X bit, Z bit). Encode the composed class via its
# commutation with Z and by whether it is the identity.
paulis = list(product(range(2), repeat=2))
two_sites = list(product(paulis, repeat=4))
class_index = {
    ((0, 0), (0, 0)): 0,
    ((0, 0), (0, 1)): 1,
    ((0, 1), (0, 1)): 2,
    ((0, 0), (1, 0)): 3,
    ((0, 1), (1, 0)): 4,
    ((1, 0), (1, 0)): 5,
}


def classes(p):
    x = [(a, b if not a else 0) for a, b in p]
    v = [0] * 6
    for i in (0, 2):
        v[class_index[tuple(sorted(x[i:i + 2]))]] += 1
    return lp.idx[tuple(v)]


labelled = [(p, classes(p)) for p in two_sites]
sizes = Counter(i for _, i in labelled)
assert [sizes[i] for i in range(lp.NM)] == lp.csize
for f, j in labelled:
    sums = [0] * lp.NM
    shadow = (-1) ** sum(p != (0, 0) for p in f)
    for e, i in labelled:
        sums[i] += (-1) ** sum(x * v + z * u for (x, z), (u, v) in zip(e, f))
    assert all(lp.K[i][j] == x and lp.Ks[i][j] == shadow * x for i, x in enumerate(sums))
print("Pauli class sizes and both transforms: exact agreement over all 256 x 256 pairs for n=2.")

from pysat.solvers import Solver

with Solver(name="cadical195", bootstrap_with=[[1]]) as solver:
    try:
        solver.interrupt()
    except NotImplementedError as e:
        print(f"CaDiCaL195 interrupt unavailable in this PySAT: {e}")
    else:
        print("CaDiCaL195 interrupt is available in this PySAT.")
