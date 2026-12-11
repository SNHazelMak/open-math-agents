"""Cyclotomic cubic-phase search for AME(n, d): psi(x)=d^(-n/2) exp(2pi i f(x)/q)."""
from __future__ import annotations
import itertools, math, os, time
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
from scipy.sparse.linalg import LinearOperator, cg

NAME = "c12101308482f86"
PARENT = "c1210124858af68"
IDEA = "Add a stage-relative squared hinge to warm-started full-space polish so cuts above the next error target contribute in proportion to their excess."

def _is_prime(m: int) -> bool:
  return m >= 2 and all(m % p for p in range(2, int(m ** 0.5) + 1))

def _prime_power(q: int):
  for p in range(2, q + 1):
    if q % p == 0:
      k, r = 0, q
      while r % p == 0: r //= p; k += 1
      return (p, k) if r == 1 else None
  return None

def _gf(q: int):
  p, k = _prime_power(q); ds = [[(a // p ** i) % p for i in range(k)] for a in range(q)]
  enc = lambda v: sum(c * p ** i for i, c in enumerate(v))
  add = [[enc([(x + y) % p for x, y in zip(ds[a], ds[b])]) for b in range(q)] for a in range(q)]
  neg = [enc([(-x) % p for x in ds[a]]) for a in range(q)]
  if k == 1: mul = [[(a * b) % p for b in range(q)] for a in range(q)]
  else:
    def pm(a, b, f):
      pr = [0] * (2 * k - 1)
      for i in range(k):
        for j in range(k): pr[i + j] = (pr[i + j] + ds[a][i] * ds[b][j]) % p
      for dg in range(2 * k - 2, k - 1, -1):
        if (c := pr[dg]):
          pr[dg] = 0
          for i in range(k): pr[dg - k + i] = (pr[dg - k + i] - c * f[i]) % p
      return enc(pr[:k])
    mul = next(mt for f in itertools.product(range(p), repeat=k)
               for mt in [[[pm(a, b, f) for b in range(q)] for a in range(q)]]
               if all(any(mt[a][b] == 1 for b in range(1, q)) for a in range(1, q)))
  return add, mul, neg, [None] + [next(b for b in range(1, q) if mul[a][b] == 1) for a in range(1, q)]

def _closure(gens, n: int):
  seen = {(tuple(range(n)), 1, 0)}
  front = list(seen)
  while front:
    nxt = []
    for gp, gs, gb in front:
      for hp, hs, hb in gens:
        c = (tuple(hp[gp[i]] for i in range(n)), gs * hs, gb ^ hb)
        if c not in seen:
          seen.add(c); nxt.append(c)
    front = nxt
  return sorted(seen)

def _build_symmetries(n: int, d: int):
  specs = []
  if n >= 4:
    specs.append((f"Z{n-1}_bord", _closure([((0,) + tuple(1 + ((i + 1) % (n - 1)) for i in range(n - 1)), 1, 0)], n)))
  if _prime_power(n - 1) and (n - 1) >= 5:
    add, mul, neg, inv = _gf(n - 1); inf = n - 1
    sq = sorted({mul[a][a] for a in range(1, inf)})
    mob = lambda fn: tuple(fn(x) for x in range(n))
    sg = [(mob(lambda x: inf if x == inf else add[x][1]), 1, 0)] + [(mob(lambda x, s=s: inf if x == inf else mul[s][x]), 1, 0) for s in sq if s != 1]
    specs.append((f"Fstab_PSL{inf}", _closure(sg, n)))
    if inf >= 7:
      psl = [p for p, _, _ in _closure(sg + [(mob(lambda x: 0 if x == inf else (inf if x == 0 else neg[inv[x]])), 1, 0)], n)]
      idp = tuple(range(n)); cp = lambda a, b: tuple(a[b[i]] for i in range(n))
      o4 = [p for p in psl if p != idp and cp(p, p) != idp and cp(cp(p, p), cp(p, p)) == idp]
      o3 = [p for p in psl if p != idp and cp(cp(p, p), p) == idp]
      found = next((H for a in o4[:8] for b in o3 for H in [_closure([(a, 1, 0), (b, 1, 0)], n)]
             if n < len(H) < len(psl) // 2 and len({p[0] for p, _, _ in H}) == n), None)
      if found:
        specs.append((f"Sub{len(found)}_PSL{inf}", found))
  if _prime_power(n) and n >= 5:
    add, mul, _, _ = _gf(n)
    gens = [(tuple(add[x][1] for x in range(n)), 1, 0)] + [(tuple(mul[a][x] for x in range(n)), 1, 0) for a in range(1, n)]
    specs.append((f"AGL1_{n}", _closure(gens, n)))
  gc = tuple((i + 1) % n for i in range(n))
  specs.append((f"Z{n}", _closure([(gc, 1, 0)], n)))
  if n % 2 == 0:
    specs.append((f"Z{n}_anti", _closure([(gc, -1, 0)], n)))
    if (d & (d - 1)) == 0 and d >= 4:
      specs.append((f"Z{n}_btw", _closure([(gc, 1, 1)], n)))
  specs.append((f"D{n}_anti", _closure([(gc, 1, 0), (tuple((n - 1 - i) % n for i in range(n)), -1, 0)], n)))
  return specs

def _entangling_monomials(n: int, d: int):
  mons, degs = [], []
  if (d & (d - 1)) == 0:
    vs = [(i, b) for i in range(n) for b in range(int(round(math.log2(d))))]
    for deg in (2, 3):
      for c in itertools.combinations(vs, deg):
        if len({s for s, _ in c}) >= 2:
          mons.append(c); degs.append(deg)
  else:
    for i, j in itertools.combinations(range(n), 2):
      mons += [((i, 1), (j, 1)), ((i, 2), (j, 1)), ((i, 1), (j, 2))]
      degs += [2, 3, 3]
    for i, j, k in itertools.combinations(range(n), 3):
      mons.append(((i, 1), (j, 1), (k, 1))); degs.append(3)
  return mons, np.array(degs, dtype=np.int32)

def _monomial_orbits(mons, degs, group, d: int):
  pow2 = (d & (d - 1)) == 0
  r = int(round(math.log2(d))) if pow2 else 1
  midx = {m: i for i, m in enumerate(mons)}
  seen, orbs, sgns, odegs, ho = set(), [], [], [], []
  for idx, m in enumerate(mons):
    if idx in seen:
      continue
    smap, half_only = {}, False
    for gp, gs, gb in group:
      j = midx[tuple(sorted((gp[s], (b + gb) % r if (pow2 and gb) else b) for s, b in m))]
      if j in smap:
        half_only |= (smap[j] != gs)
      else:
        smap[j] = gs
    seen.update(smap)
    items = sorted(smap.items())
    orbs.append([k for k, _ in items])
    sgns.append([1 if half_only else s for _, s in items])
    odegs.append(int(degs[idx])); ho.append(half_only)
  return orbs, sgns, np.array(odegs, dtype=np.int32), np.array(ho, dtype=bool)

def _cut_orbits(P, grp):
  even = (P.n % 2 == 0); cmap = {}
  for i, (S, Sc) in enumerate(P.cuts):
    cmap[frozenset(S)] = i
    if even: cmap[frozenset(Sc)] = i
  seen, reps, wts = set(), [], []
  for i, (S, _) in enumerate(P.cuts):
    if i in seen: continue
    orb = {cmap[frozenset(gp[k] for k in S)] for gp, _, _ in grp}
    seen.update(orb); reps.append(i); wts.append(len(orb))
  return reps, np.array(wts, dtype=np.float64)

def _build_features(n: int, d: int):
  N = d ** n; rem = np.arange(N, dtype=np.int64); cs = np.empty((n, N), dtype=np.int16)
  for i in range(n - 1, -1, -1): cs[i] = rem % d; rem //= d
  if (d & (d - 1)) == 0:
    return {(i, b): ((cs[i] >> b) & 1).astype(np.int16) for i in range(n) for b in range(int(round(math.log2(d))))}
  return {k: v for i in range(n) for k, v in (((i, 1), cs[i]), ((i, 2), (cs[i] * cs[i]) % d))}

def _build_basis(feats, mons, orbs, sgns, q: int, N: int):
  B = np.empty((len(orbs), N), dtype=np.uint8)
  for ki, (orb, sg) in enumerate(zip(orbs, sgns)):
    acc = np.zeros(N, dtype=np.int16)
    for mi, s in zip(orb, sg):
      m = mons[mi]; pr = feats[m[0]].copy()
      for v in m[1:]: pr *= feats[v]
      acc += s * pr
    B[ki] = (acc % q).astype(np.uint8)
  return B

def _fp_rank(M: np.ndarray, p: int) -> int:
  A = (M % p).astype(np.int32, copy=True); rows, cols = A.shape; r = 0
  for c in range(cols):
    piv = next((i for i in range(r, rows) if A[i, c]), -1)
    if piv < 0: continue
    if piv != r: A[[r, piv]] = A[[piv, r]]
    if p == 2:
      for i in range(r + 1, rows):
        if A[i, c]: A[i, c:] ^= A[r, c:]
    else:
      inv = pow(int(A[r, c]), p - 2, p)
      if inv != 1: A[r, c:] = (A[r, c:] * inv) % p
      for i in range(r + 1, rows):
        if (f := int(A[i, c])): A[i, c:] = (A[i, c:] - f * A[r, c:]) % p
    r += 1
    if r == rows: break
  return r

def _eval_stream(e2_it, wts, thresh: float, mode: str, nc: int):
  tw, errs, acc, mx2 = float(wts.sum()), np.empty(nc), 0.0, 0.0
  for i, e2 in e2_it:
    errs[i] = math.sqrt(e2); mx2 = max(mx2, e2)
    acc += wts[i] * (math.log1p(e2) if mode == "log" else e2)
    if (acc / tw if mode == "log" else mx2 + 0.30 * acc / tw) > thresh: return None
  return (acc / tw if mode == "log" else mx2 + 0.30 * acc / tw), math.sqrt(mx2), errs

class _QuadRankAccel:
  def __init__(self, P, mons, orbs, sgns, odegs, reps, q: int):
    d = P.d; pow2 = (d & (d - 1)) == 0; self.enabled = pow2 or _is_prime(d)
    if not self.enabled: return
    self.p = 2 if pow2 else d; self.step = q // self.p
    self.r = int(round(math.log2(d))) if pow2 else 1; self.m = P.n * self.r
    self.edges = {ki: [(s0 * self.r + (b0 if pow2 else 0), s1 * self.r + (b1 if pow2 else 0), s % self.p)
             for mi, s in zip(orb, sg) for (s0, b0), (s1, b1) in [mons[mi]]]
           for ki, (orb, sg, dg) in enumerate(zip(orbs, sgns, odegs)) if dg == 2}
    self.rc = [([s * self.r + u for s in P.cuts[i][0] for u in range(self.r)],
                [s * self.r + u for s in P.cuts[i][1] for u in range(self.r)]) for i in reps]

  def can_use(self, c, d2, d3) -> bool:
    return self.enabled and (not len(d3) or not np.any(c[d3])) and (not len(d2) or not np.any(c[d2] % self.step))

  def eval_errs(self, c, wts, order, thresh: float, mode: str):
    p = self.p; A = np.zeros((self.m, self.m), dtype=np.int32)
    for ki, es in self.edges.items():
      if (vp := (int(c[ki]) // self.step) % p):
        for a, b, sg in es:
          v = (vp * sg) % p; A[a, b] = (A[a, b] + v) % p; A[b, a] = (A[b, a] + v) % p
    gen = ((i, float(p ** (len(self.rc[i][0]) - _fp_rank(A[np.ix_(*self.rc[i])], p)) - 1)) for i in order)
    return _eval_stream(gen, wts, thresh, mode, len(self.rc))

def _eval_c64(psi_c64, shape, D, perms, wts, eye64, order, thresh: float, mode: str):
  pt, invD = psi_c64.reshape(shape), 1.0 / D
  def gen():
    for i in order:
      M = pt.transpose(perms[i]).reshape(D, -1); G = D * (M @ M.conj().T) - eye64
      yield i, max(float(np.vdot(G, G).real) * invD, 0.0)
  return _eval_stream(gen(), wts, thresh, mode, len(perms))

def _discrete_pt(P, B, mons, orbs, sgns, odegs, ho, reps, wts, q: int, bud: float,
                 rng, log, rst: int, tag: str, seed_cs=None, mode: str = "log",
                 cprob: float = 0.30, log_start: bool = False, n_rep: int = 8):
  t_end = time.time() + bud; K, N = B.shape; D, d, sh = P.D, P.d, P.shape
  perms = [P.cuts[i][0] + P.cuts[i][1] for i in reps]; eye64 = np.eye(D, dtype=np.complex64)
  lut = (np.exp(2j * np.pi * np.arange(q) / q) / math.sqrt(N)).astype(np.complex64)
  accel = _QuadRankAccel(P, mons, orbs, sgns, odegs, reps, q)
  d2, d3 = np.flatnonzero(odegs == 2), np.flatnonzero(odegs == 3)
  sp = (q // 2) if (d & (d - 1)) == 0 else (q // math.gcd(q, d))
  gnz, half = np.arange(sp, q, sp, dtype=np.int16), q // 2
  osites = [set().union(*({s for s, _ in mons[mi]} for mi in orb)) for orb in orbs]
  ccross = [np.array([ki for ki, ss in enumerate(osites) if (ss & Ss) and not ss.issubset(Ss)] or list(range(K)),
                     dtype=np.int32) for idx in reps for Ss in [set(P.cuts[idx][0])]]
  temps = np.geomspace(1e-3, 0.35 if mode == "log" else 0.55, n_rep)
  C = np.zeros((n_rep, K), dtype=np.int16); n_seed = min(len(seed_cs) if seed_cs else 0, n_rep // 2)
  for r in range(n_rep):
    if r < n_seed:
      C[r] = seed_cs[r] % q
      if r > 0 and len(d3):
        for jj in rng.choice(d3, size=min(2, len(d3)), replace=False):
          C[r, jj] = half if ho[jj] else int(rng.integers(1, q))
    else:
      for _ in range(16):
        ct = np.zeros(K, dtype=np.int16)
        if len(d2):
          for jj in d2[rng.random(len(d2)) < rng.uniform(0.25, 0.65)]:
            ct[jj] = half if ho[jj] else (int(rng.choice(gnz)) if (r < n_rep // 2 or rng.random() < 0.5) else int(rng.integers(1, q)))
        if (r >= n_rep // 2 or mode != "log") and len(d3) and cprob > 0:
          for jj in d3[rng.random(len(d3)) < min(0.15, 4.0 / max(len(d3), 1))]:
            ct[jj] = half if ho[jj] else int(rng.integers(1, q))
        if not log_start: C[r] = ct; break
        res0 = (accel.eval_errs(ct, wts, np.arange(len(perms)), 1e9, mode) if accel.can_use(ct, d2, d3)
                else _eval_c64(lut[(ct.astype(np.int32) @ B) % q], sh, D, perms, wts, eye64, np.arange(len(perms)), 1e9, mode))
        if res0 is not None and res0[1] >= 0.1: C[r] = ct; break
      else: C[r] = ct
  F, Fv = np.empty((n_rep, N), dtype=np.uint8), np.zeros(n_rep, dtype=bool)
  E, Merr, A4s, Ords = np.empty(n_rep), np.empty(n_rep), np.empty(n_rep), [np.arange(len(perms)) for _ in range(n_rep)]
  for r in range(n_rep):
    if accel.can_use(C[r], d2, d3): res = accel.eval_errs(C[r], wts, Ords[r], 1e9, mode)
    else:
      F[r], Fv[r] = ((C[r].astype(np.int32) @ B) % q).astype(np.uint8), True
      res = _eval_c64(lut[F[r]], sh, D, perms, wts, eye64, Ords[r], 1e9, mode)
    E[r], Merr[r], errs = res; A4s[r] = float(np.dot(wts, errs * errs)); Ords[r] = np.argsort(-errs)
  if log_start:
    e0 = P.cut_errors((np.exp(2j * np.pi * ((C[0].astype(np.int32) @ B) % q) / q) / math.sqrt(N)).reshape(sh))
    log({"max_err": float(e0.max()), "mean_err": float(e0.mean()), "A4_proxy": float(2.0 * np.sum(e0 * e0)),
         "restart": rst, "phase": f"{tag}_init", "grad_norm": None})
  bei, bmi = int(np.argmin(E)), int(np.argmin(Merr))
  bc_log, best_e, bc_mm, best_m, best_a4 = C[bei].copy(), float(E[bei]), C[bmi].copy(), float(Merr[bmi]), float(A4s[bmi])
  last_log, steps = time.time(), 0
  while time.time() < t_end and best_m > 1e-6:
    for r in range(n_rep):
      if rng.random() < 0.45:
        pool = ccross[int(Ords[r][0])]; j = int(pool[rng.integers(len(pool))])
      elif len(d3) and rng.random() < cprob * (0.35 if (r < n_rep // 2 and mode == "log") else 1.25):
        nz3 = d3[C[r, d3] != 0]
        j = int(nz3[rng.integers(len(nz3))]) if (len(nz3) and rng.random() < 0.55) else int(d3[rng.integers(len(d3))])
      else: j = int(d2[rng.integers(len(d2))]) if len(d2) else int(rng.integers(K))
      ov = int(C[r, j])
      if ho[j]: nv = 0 if ov else half
      else:
        u = rng.random()
        if ov and u < 0.38: nv = 0
        elif u < 0.72 and (odegs[j] == 2 or rng.random() < 0.45):
          nv = int(gnz[rng.integers(len(gnz))]); nv = 0 if nv == ov else nv
        elif u < 0.88: nv = (ov + (1 if rng.random() < 0.5 else -1)) % q
        else: nv = int(rng.integers(q)); nv = (ov + 1) % q if nv == ov else nv
      C[r, j] = nv; thresh = E[r] - temps[r] * math.log(max(rng.random(), 1e-15))
      if accel.can_use(C[r], d2, d3):
        res, fn, fok = accel.eval_errs(C[r], wts, Ords[r], thresh, mode), F[r], False
      else:
        if not Fv[r]:
          C[r, j] = ov; F[r] = ((C[r].astype(np.int32) @ B) % q).astype(np.uint8); Fv[r] = True; C[r, j] = nv
        dl = (nv - ov) % q
        fn = (((F[r] + np.uint8(dl) * B[j]) % np.uint8(q)).astype(np.uint8) if q <= 16
              else ((F[r].astype(np.uint16) + dl * B[j].astype(np.uint16)) % q).astype(np.uint8))
        fok, res = True, _eval_c64(lut[fn], sh, D, perms, wts, eye64, Ords[r], thresh, mode)
      steps += 1
      if res is None: C[r, j] = ov; continue
      en, mn, errs = res; E[r], Merr[r], A4s[r], Ords[r] = en, mn, float(np.dot(wts, errs * errs)), np.argsort(-errs)
      if fok: F[r], Fv[r] = fn, True
      else: Fv[r] = False
      if en < best_e - 1e-9: best_e, bc_log = en, C[r].copy()
      if mn < best_m - 1e-9: best_m, bc_mm, best_a4 = mn, C[r].copy(), A4s[r]
      if mn <= 1e-6: break
    if steps % (n_rep * 3) == 0:
      for r in range(n_rep - 1):
        if (db := (1.0 / temps[r] - 1.0 / temps[r + 1]) * (E[r + 1] - E[r])) >= 0.0 or rng.random() < math.exp(db):
          C[[r, r + 1]], F[[r, r + 1]] = C[[r + 1, r]], F[[r + 1, r]]
          Fv[r], Fv[r + 1] = Fv[r + 1], Fv[r]; E[r], E[r + 1] = E[r + 1], E[r]
          Merr[r], Merr[r + 1] = Merr[r + 1], Merr[r]; A4s[r], A4s[r + 1] = A4s[r + 1], A4s[r]
          Ords[r], Ords[r + 1] = Ords[r + 1], Ords[r]
    if time.time() - last_log >= 2.5 or best_m <= 1e-6:
      last_log = time.time()
      log({"max_err": best_m, "mean_err": float(np.min(Merr)), "A4_proxy": float(2.0 * best_a4),
           "E_pt": best_e, "steps": steps, "restart": rst, "phase": tag, "grad_norm": None})
      if best_m <= 1e-6: break
  to_psi = lambda cv: (np.exp(2j * np.pi * ((cv.astype(np.int32) @ B) % q) / q) / math.sqrt(N)).reshape(sh)
  return bc_log, bc_mm, to_psi(bc_log), to_psi(bc_mm)

def _lbfgs_polish(P, psi0: np.ndarray, t_end: float, log, rst: int, phase_only: bool, taus, ancs, tail=False):
  D, sh = P.D, P.shape; N = int(np.prod(sh)); invN = 1.0 / math.sqrt(N)
  perms = [S + Sc for S, Sc in P.cuts]; invs = [list(np.argsort(p)) for p in perms]; nc, eye = len(perms), np.eye(D)
  if phase_only:
    x = np.angle(psi0.ravel()).astype(np.float64); best_psi = (np.exp(1j * x) * invN).reshape(sh)
  else:
    psi0 = psi0 / np.linalg.norm(psi0); x = np.concatenate([psi0.ravel().real, psi0.ravel().imag]); best_psi = psi0.copy()
  best_m = float(P.cut_errors(best_psi).max()); last_log, last_gn = [time.time()], [0.0]
  tag = "phase_lbfgs" if phase_only else "full_lbfgs"
  for si, (tau, anc) in enumerate(zip(taus, ancs)):
    if (rem := t_end - time.time()) <= 0.15 or best_m < 1e-12: break
    s_end = time.time() + rem / (len(taus) - si)
    target = (0.9 * best_m) ** 2 if tail else 0.0
    def fg(v):
      if phase_only: z = np.exp(1j * v) * invN; psi = z.reshape(sh)
      else: nrm = math.sqrt(float(v @ v)); u = v / nrm; psi = (u[:N] + 1j * u[N:]).reshape(sh)
      es, gs = np.empty(nc), []
      for i, (p, ip) in enumerate(zip(perms, invs)):
        M = psi.transpose(p).reshape(D, -1); A = D * (M @ M.conj().T) - eye
        es[i] = max(float(np.vdot(A, A).real) / D, 0.0); gs.append((4.0 * (A @ M)).reshape(sh).transpose(ip).ravel())
      merr = math.sqrt(float(es.max()))
      nonlocal best_m, best_psi
      if merr < best_m: best_m, best_psi = merr, psi.copy()
      mx = float(es.max()); ex = np.exp(tau * (es - mx)); Z = float(ex.sum())
      f = (mx + math.log(Z / nc) / tau) + anc * float(es.mean()); gc = np.zeros(N, dtype=complex)
      weights = ex / Z + anc / nc
      if tail:
        excess = np.maximum(es - target, 0.0)
        scale = 0.5 / max(target, 1e-12)
        f += scale * float(excess @ excess)
        weights += 2.0 * scale * excess
      for w, gi in zip(weights, gs): gc += w * gi
      g = -np.imag(np.conj(gc) * z) if phase_only else ((gu := np.concatenate([gc.real, gc.imag])) - float(gu @ u) * u) / nrm
      last_gn[0] = float(np.linalg.norm(g))
      if time.time() - last_log[0] >= 3.0:
        last_log[0] = time.time()
        log({"max_err": merr, "mean_err": float(np.sqrt(es).mean()), "A4_proxy": float(2.0 * es.sum()),
            "grad_norm": last_gn[0], "tau": tau, "restart": rst, "phase": tag})
      return f, g
    try:
      x = minimize(fg, x, jac=True, method="L-BFGS-B",
                  callback=lambda _: (_ for _ in ()).throw(StopIteration) if (time.time() >= s_end or best_m < 1e-12) else None,
                  options={"maxiter": 800, "maxcor": 25, "gtol": 1e-13, "ftol": 1e-16}).x
    except StopIteration:
      x = np.angle(best_psi.ravel()) if phase_only else np.concatenate([best_psi.ravel().real, best_psi.ravel().imag])
  ef = P.cut_errors(best_psi)
  log({"max_err": float(ef.max()), "mean_err": float(ef.mean()), "A4_proxy": float(2.0 * np.sum(ef * ef)),
       "grad_norm": last_gn[0], "restart": rst, "phase": f"{tag}_end"})
  return best_psi

def _lm_polish(P, psi: np.ndarray, t_end: float, log, rst: int, iters: int = 30):
  D, sh = P.D, P.shape; N = int(np.prod(sh))
  perms = [S + Sc for S, Sc in P.cuts]; invs = [list(np.argsort(p)) for p in perms]; eye = np.eye(D)
  to_c = lambda v: (v[:N] + 1j * v[N:]).reshape(sh); to_r = lambda z: np.concatenate([z.ravel().real, z.ravel().imag])
  loss = lambda pa: sum(float(np.vdot(A, A).real) for p in perms for M in [pa.transpose(p).reshape(D, -1)]
                       for A in [D * (M @ M.conj().T) - eye])
  psi = psi / np.linalg.norm(psi); f, best_psi, best_m, lam = loss(psi), psi.copy(), P.metrics(psi)["max_err"], 1e-5
  for _ in range(iters):
    if time.time() >= t_end or best_m < 1e-13: break
    Ms = [psi.transpose(p).reshape(D, -1) for p in perms]; jtr = np.zeros(sh, dtype=complex)
    for M, ip in zip(Ms, invs): jtr += (2.0 * D * ((D * (M @ M.conj().T) - eye) @ M)).reshape(sh).transpose(ip)
    b = -to_r(jtr); gn = float(np.linalg.norm(b))
    def mv(v):
      vc, out = to_c(v), np.zeros(sh, dtype=complex)
      for M, p, ip in zip(Ms, perms, invs):
        W = vc.transpose(p).reshape(D, -1) @ M.conj().T
        out += (2.0 * D * (D * (W + W.conj().T) @ M)).reshape(sh).transpose(ip)
      return to_r(out) + lam * v
    delta, _ = cg(LinearOperator((2 * N, 2 * N), matvec=mv, dtype=float), b, maxiter=150, rtol=1e-9)
    cand = psi + to_c(delta); fc = loss(cand)
    if fc < f:
      psi, f, lam = cand, fc, max(lam / 10.0, 1e-14)
      e = P.cut_errors(psi); merr = float(e.max())
      if merr < best_m: best_m, best_psi = merr, (psi / np.linalg.norm(psi)).copy()
      log({"max_err": merr, "mean_err": float(e.mean()), "A4_proxy": float(2.0 * np.sum(e * e)),
           "grad_norm": gn, "lam": lam, "restart": rst, "phase": "lm"})
    else:
      lam *= 10.0
      if lam > 1e8: break
  return best_psi

def search(problem, rng, budget_s, log):
  t_end = time.time() + budget_s; n, d = problem.n, problem.d; N = d ** n
  q_s = 8 if (8 % d == 0) else 2 * d; q_choices = (q_s, 2 * q_s)
  mons, degs = _entangling_monomials(n, d); feats = _build_features(n, d); sym_specs = _build_symmetries(n, d)
  full_grp = [(tuple(range(n)), 1, 0)]
  f_orbs, f_sgns, f_degs, f_ho = _monomial_orbits(mons, degs, full_grp, d)
  f_reps, f_wts = _cut_orbits(problem, full_grp); f_B_cache = {}; best_psi, best_merr = None, float("inf")

  def consider(pc):
    nonlocal best_psi, best_merr
    e = problem.cut_errors(pc); merr = float(e.max())
    if merr < best_merr:
      best_merr, best_psi = merr, (pc / np.linalg.norm(pc)).copy()
    return e, merr

  def lift(c_o, orbs, sgns, qv):
    cf = np.zeros(len(mons), dtype=np.int16)
    for val, orb, sg in zip(c_o, orbs, sgns):
      if val:
        for mi, sm in zip(orb, sg):
          cf[mi] = (cf[mi] + int(val) * sm) % qv
    return cf

  warm_start = False
  if os.getenv("AME_NO_SEED") != "1":
    declared = getattr(problem, "init_from", None)
    runs = Path(__file__).resolve().parents[2] / "runs"
    paths = ([Path(declared)] if declared else
             runs.glob(f"*/state_n{n}_d{d}_*.npy") if os.getenv("AME_NO_FALLBACK") != "1" else [])
    seed_end = min(t_end, time.time() + min(4.0, 0.05 * budget_s))
    for path in paths:
      if time.time() >= seed_end: break
      try:
        state = np.load(path, allow_pickle=False)
        if state.shape not in (problem.shape, (N,)) or state.dtype.kind not in "fci": continue
        state = state.astype(np.complex128).reshape(problem.shape)
        norm = np.linalg.norm(state)
        if not np.isfinite(norm) or norm == 0: continue
      except (OSError, ValueError, EOFError):
        continue
      consider(state / norm)
      warm_start = best_psi is not None
    if warm_start:
      e = problem.cut_errors(best_psi)
      log({"max_err": best_merr, "mean_err": float(e.mean()), "A4_proxy": float(2.0 * np.sum(e * e)),
           "restart": 0, "phase": "checkpoint", "grad_norm": 0.0})

  n_restarts = max(2, min(12, int(budget_s // 140.0))) if budget_s >= 240.0 else max(2, min(6, int(budget_s // 5.0)))
  restart = 0
  while time.time() < t_end - 0.25 and best_merr > 1e-12:
    rem = t_end - time.time()
    r_bud = min(rem, max(rem / max(1, n_restarts - restart), 125.0 if budget_s >= 240.0 else 4.0))
    r_end = min(t_end, time.time() + r_bud); q = q_choices[restart % 2]
    s_seeds, p_lf = [], None
    for sub in range(2):
      g_name, G = sym_specs[(2 * restart + sub) % len(sym_specs)]
      orbs, sgns, odegs, oho = _monomial_orbits(mons, degs, G, d); reps, wts = _cut_orbits(problem, G)
      B_sym = _build_basis(feats, mons, orbs, sgns, q, N)
      c_ls, c_ms, p_ls, p_ms = _discrete_pt(
        problem, B_sym, mons, orbs, sgns, odegs, oho, reps, wts, q, min(r_end - time.time(), r_bud * 0.13),
        rng, log, restart, f"pt_{g_name}_q{q}", mode="log", cprob=0.30,
        log_start=(restart == 0 and sub == 0), n_rep=8)
      el, _ = consider(p_ls); em, _ = consider(p_ms)
      s_seeds += [lift(c_ls, orbs, sgns, q), lift(c_ms, orbs, sgns, q)]
      p_lf = p_ls if p_lf is None else p_lf
      if best_merr < 1e-9:
        log({"max_err": best_merr, "mean_err": float(min(el.mean(), em.mean())),
          "A4_proxy": float(2.0 * min(np.sum(el * el), np.sum(em * em))),
          "restart": restart, "phase": f"hit_{g_name}_q{q}", "grad_norm": 0.0}); break
    if best_merr < 1e-9: break

    if r_end - time.time() > 0.5:
      if q not in f_B_cache: f_B_cache[q] = _build_basis(feats, mons, f_orbs, f_sgns, q, N)
      B_full = f_B_cache[q]
      c_lf, c_mf, p_lf, p_mf = _discrete_pt(
        problem, B_full, mons, f_orbs, f_sgns, f_degs, f_ho, f_reps, f_wts, q, min(r_end - time.time(), r_bud * 0.14),
        rng, log, restart, f"pt_full_log_q{q}", seed_cs=s_seeds[:3], mode="log", cprob=0.25, n_rep=6)
      consider(p_lf); consider(p_mf)
      if best_merr < 1e-9:
        eb = problem.cut_errors(best_psi)
        log({"max_err": best_merr, "mean_err": float(eb.mean()), "A4_proxy": float(2.0 * np.sum(eb * eb)),
          "restart": restart, "phase": f"hit_full_q{q}", "grad_norm": 0.0}); break
      if (t_1b2 := min(r_end - time.time(), r_bud * 0.10)) > 0.4:
        _, _, p_lf2, p_mf2 = _discrete_pt(
          problem, B_full, mons, f_orbs, f_sgns, f_degs, f_ho, f_reps, f_wts, q, t_1b2,
          rng, log, restart, f"pt_full_mm_q{q}", seed_cs=[c_lf, c_mf], mode="mm", cprob=0.55, n_rep=6)
        consider(p_lf2); consider(p_mf2)
        if best_merr < 1e-9: break

    launch = p_lf if (restart % 2 == 0) else best_psi
    psi_l = (np.exp(1j * (np.angle(launch.ravel()) + rng.normal(0.0, 0.04, size=N))) / math.sqrt(N)).reshape(problem.shape)
    if (t_2a := min(r_end - time.time(), r_bud * 0.20)) > 0.5 and best_merr > 1e-12:
      psi_ph = _lbfgs_polish(problem, psi_l, time.time() + t_2a, log, restart, True, (4.0, 16.0), (0.08, 0.02))
      consider(psi_ph)
      if best_merr < 0.05 and time.time() < r_end - 0.3:
        consider(_lm_polish(problem, best_psi, min(r_end, time.time() + 4.0), log, restart))
      if best_merr < 1e-12: break
    else:
      psi_ph = psi_l

    if (t_2b := r_end - time.time()) > 0.5 and best_merr > 1e-12:
      s2b = psi_ph if problem.metrics(psi_ph)["max_err"] < 1.2 * problem.metrics(psi_l)["max_err"] else psi_l
      if warm_start and best_merr < problem.metrics(s2b)["max_err"]:
        s2b = best_psi
      consider(_lbfgs_polish(problem, s2b, time.time() + t_2b * 0.88, log, restart, False, (6.0, 20.0, 48.0), (0.05, 0.015, 0.005), tail=warm_start))
      if best_merr < 0.15 and time.time() < r_end - 0.2:
        consider(_lm_polish(problem, best_psi, r_end, log, restart))
    restart += 1
  return best_psi if best_psi is not None else problem.random_state(rng)

# replicate 0 of seed-phasepoly
