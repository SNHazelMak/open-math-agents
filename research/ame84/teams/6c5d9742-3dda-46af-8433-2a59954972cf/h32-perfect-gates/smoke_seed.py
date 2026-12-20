import sys, time, itertools
import numpy as np
sys.path.insert(0, '.')
from h32lib import *

t = time.time()
for gT in (False, True):
    for cT in (False, True):
        C = Circuit(gT, cT)
        U = C.unitary(C.cliffs, [np.zeros(16)] * 6)
        assert np.allclose(U.conj().T @ U, np.eye(256))
        e, _ = cut_errs_grad(choi(U), need_grad=False)
        flat = np.sum(np.sqrt(e) < 1e-10)
        bad = [cut_list()[i][0] for i in range(35) if np.sqrt(e[i]) >= 1e-10]
        print(gT, cT, 'flat', flat, 'bad', bad, 'maxerr', np.sqrt(e.max()))
print('dets L', [det(mat(s)) for s in GATE_L], 'dets C', [det(mat(s)) for s in CLIFF_S])
rng = np.random.default_rng(0)
print('2-unitary', [is_2unitary(gate_matrix(p, rng.uniform(0, 6.3, 16))) for p in Circuit().perms])
print(time.time() - t)
