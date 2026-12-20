import sys, time
sys.argv = ['x', '--tag', '_smoke']
import numpy as np
sys.path.insert(0, '.')
import h32_job as J

rng = np.random.default_rng(5)
x = np.concatenate([rng.normal(scale=0.5, size=J.NW), rng.uniform(0, 6, J.NT)])
base = list(J.C.cliffs)
t = time.time(); f, g = J.lse_obj(x, base, 0.05); print('lse eval s', time.time() - t)
for i in [3, 77, 130, 200]:
    d = np.zeros_like(x); d[i] = 1e-6
    fd = (J.lse_obj(x + d, base, 0.05)[0] - J.lse_obj(x - d, base, 0.05)[0]) / 2e-6
    print('lse', i, g[i], fd)
psi = J.np.load(J.os.path.join(J.ROOT, 'evo', 'best_state.npy')).astype(complex)
R, _ = J.polar(psi.reshape(256, 256) * 16)
f, g = J.fit_obj(x, base, R)
for i in [5, 150]:
    d = np.zeros_like(x); d[i] = 1e-6
    print('fit', i, g[i], (J.fit_obj(x + d, base, R)[0] - J.fit_obj(x - d, base, R)[0]) / 2e-6)
v = np.concatenate([psi.ravel().real, psi.ravel().imag]) * 1.3
f, g = J.amb_obj(v, 0.01)
for i in [11, 70000]:
    d = np.zeros_like(v); d[i] = 1e-6
    print('amb', i, g[i], (J.amb_obj(v + d, 0.01)[0] - J.amb_obj(v - d, 0.01)[0]) / 2e-6)
print('record via cut_errs', np.sqrt(J.cut_errs_grad(psi / np.linalg.norm(psi), need_grad=False)[0].max()))
