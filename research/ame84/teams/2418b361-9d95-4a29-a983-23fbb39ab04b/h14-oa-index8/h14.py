import argparse
import hashlib
import io
import itertools as it
import json
import os
from pathlib import Path
import sys
import time
import traceback

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
            "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[var] = "4"

import numpy as np
from scipy.optimize import minimize
from scipy.sparse import csr_matrix, bmat
from scipy.sparse.csgraph import connected_components
from scipy.special import logsumexp, softmax

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from engine.core import Problem

P = Problem(8, 4)
C = 0.46410161513775405
W = np.arange(65536, dtype=np.int32)
WT = np.array([int(i).bit_count() for i in W], np.int32)
FOURS = np.array([a for a in it.combinations(range(8), 4) if 0 in a])
TRIPLES = list(it.combinations(range(8), 3))
MASKS = (1 << np.arange(16)).astype(np.uint16)
GENS = np.array(list(it.combinations(range(4), 2)), int)
STARTS = ("binary-quadratic", "Z4-quadratic", "uniform-random-phase", "complex-Gaussian")
IDENTITY = np.arange(16).reshape(8, 2)


def write(path, data):
    tmp = path.with_name(path.name + ".tmp")
    with tmp.open("wb") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def js(path, value):
    write(path, (json.dumps(value, indent=2) + "\n").encode())


def fwht(x):
    x = x.astype(np.int64, copy=True)
    for i in range(16):
        t = x.reshape(-1, 2, 1 << i)
        a, b = t[:, 0].copy(), t[:, 1].copy()
        t[:, 0], t[:, 1] = a + b, a - b
    return x


def rank(values):
    basis = {}
    for x in map(int, values):
        while x:
            k = x.bit_length()
            if k not in basis:
                basis[k] = x
                break
            x ^= basis[k]
    return len(basis)


def verify(words, require_perfect=True):
    assert len(words) == len(np.unique(words)) == 2048
    indicator = np.zeros(65536, dtype=np.int64)
    indicator[words] = 1
    walsh = fwht(indicator)
    correlations = fwht(walsh ** 2)
    assert np.all(correlations % 65536 == 0)
    correlations //= 65536
    distance = int(WT[1:][correlations[1:] > 0].min())
    dual_distance = int(WT[1:][walsh[1:] != 0].min())
    if require_perfect:
        assert distance == 4 and dual_distance >= 8
    translated = words ^ words[0]
    r = rank(translated)
    kernel = np.count_nonzero(correlations == 2048)
    assert int(kernel) & (int(kernel) - 1) == 0
    status = np.where(WT == 8, (walsh != 0) + (np.abs(walsh) == 2048).astype(np.uint8), 0)
    return (r, int(kernel).bit_length() - 1), status.astype(np.uint8), distance, dual_distance


def linear_code():
    syndrome = np.zeros(65536, dtype=np.uint8)
    for i in range(16):
        syndrome ^= np.where(W & (1 << i), 16 | i, 0).astype(np.uint8)
    return W[syndrome == 0]


def nonlinear_codes():
    rng = np.random.default_rng(14)
    u = W[:128]
    v = np.array([w for w in u if np.bitwise_xor.reduce(
        [i + 1 for i in range(7) if (1 << i) & w], initial=0, dtype=np.int32) == 0])
    a = W[:16]
    assert np.array_equal(v[a[:, None] ^ a], v[:, None] ^ v)
    quad = ((a[:, None] >> GENS[:, 0]) & (a[:, None] >> GENS[:, 1]) & 1)
    for n in range(350):
        if n < 300:
            f = np.r_[0, rng.integers(0, 2, 15)]
            family = "vasilev-random"
        else:
            coeff = rng.choice(63, size=1)[0] + 1
            slopes = rng.integers(0, 2, 4)
            f = (quad @ ((coeff >> np.arange(6)) & 1)
                 + ((a[:, None] >> np.arange(4)) & 1) @ slopes) % 2
            family = "vasilev-quadratic"
        low = u[None, :] | ((u[None, :] ^ v[:, None]) << 7)
        last = (WT[u][None, :] & 1) ^ f[:, None]
        words = low | (last << 14) | (((WT[low] & 1) ^ last) << 15)
        yield family, words.ravel(), f.tolist()


def matchings(n):
    if n == 0:
        return np.zeros((1, 0), dtype=np.uint8)
    prev = matchings(n - 2)
    out = np.empty((len(prev) * (n - 1), n), dtype=np.uint8)
    for j in range(1, n):
        chunk = out[(j - 1)*len(prev):j*len(prev)]
        chunk[:, :2] = (0, j)
        chunk[:, 2:] = np.r_[1:j, j+1:n][prev]
    return out


def four_masks(ms):
    pairs = MASKS[ms[:, ::2]] | MASKS[ms[:, 1::2]]
    return (pairs[:, FOURS[:, 0]] | pairs[:, FOURS[:, 1]]
            | pairs[:, FOURS[:, 2]] | pairs[:, FOURS[:, 3]])


def classify(ms, status):
    out = np.empty(len(ms), np.uint8)
    for i in range(0, len(ms), 65536):
        s = slice(i, i + 65536)
        out[s] = status[four_masks(ms[s])].max(axis=1)
    return out


def encode(words, pairs):
    bits = (words[:, None] >> pairs.ravel()) & 1
    return bits @ (1 << np.arange(15, -1, -1))


def pack(words, axes):
    val = np.zeros(len(words), np.int32)
    for j in axes:
        val = (val << 2) | ((words >> (14 - 2*j)) & 3)
    return val


def matching_keys(ms):
    a, b = ms[:, ::2].astype(np.uint64), ms[:, 1::2].astype(np.uint64)
    return ((a << (4*b)) | (b << (4*a))).sum(axis=1, dtype=np.uint64)


def affine_reps(ms, passes, deadline):
    keys = matching_keys(ms)
    order = np.argsort(keys)
    sorted_keys = keys[order]
    basis = np.array([b for b in it.permutations(range(1, 16), 4)
                      if rank(b) == 4], dtype=np.uint8)
    maps = np.zeros((len(basis), 16), np.uint8)
    for i in range(4):
        maps ^= basis[:, i:i+1] * ((np.arange(16, dtype=np.uint8) >> i) & 1)
    maps = (maps[:, None, :] ^ np.arange(16, dtype=np.uint8)[None, :, None]).reshape(-1, 16)
    remaining = passes.copy()
    for i in np.flatnonzero(passes):
        if time.monotonic() >= deadline:
            return
        if remaining[i]:
            orbit = order[np.searchsorted(sorted_keys, matching_keys(maps[:, ms[i]]))]
            assert passes[orbit].all()
            remaining[orbit] = False
            yield int(i), int(len(np.unique(orbit)))


class SparseCut:
    def __init__(self, rows, cols, d):
        size = len(rows)
        order = np.argsort(cols)
        lo = np.searchsorted(cols[order], cols)
        count = np.bincount(cols, minlength=d)[cols]
        self.i = np.repeat(np.arange(size, dtype=np.int32), count)
        self.j = order[np.repeat(lo - np.cumsum(count) + count, count) + np.arange(count.sum())]
        rho = rows[self.i] * d + rows[self.j]
        unique, self.ij = np.unique(rho, return_inverse=True)
        self.nr = len(unique)
        self.diagonal = unique // d == unique % d
        self.d = d

    def rho(self, z, zc):
        products = z[self.i] * zc[self.j]
        return (np.bincount(self.ij, weights=products.real, minlength=self.nr)
                + 1j*np.bincount(self.ij, weights=products.imag, minlength=self.nr))

    def grad(self, z, rho):
        values = rho[self.ij] * z[self.j]
        return 4*self.d*(np.bincount(self.i, weights=values.real, minlength=len(z))
                         + 1j*np.bincount(self.i, weights=values.imag, minlength=len(z)))

    def defect(self, rho):
        rho = self.d * rho
        rho[self.diagonal] -= 1
        return ((rho.real**2 + rho.imag**2).sum() + self.d - self.diagonal.sum()) / self.d


def pattern_components(rows, cols, d):
    m = csr_matrix((np.ones(len(rows), np.int16), (rows, cols)), shape=(d, d))
    n, labels = connected_components(bmat([[None, m], [m.T, None]], format="csr"),
                                     directed=False)
    return m, n, labels[:d], labels[d:]


class BlockCut:
    def __init__(self, rows, cols, d):
        _, n, ra, ca = pattern_components(rows, cols, d)
        nr = np.bincount(ra, minlength=n)
        nc = np.bincount(ca, minlength=n)
        n_edges = np.bincount(ra[rows], minlength=n)
        if not np.array_equal(n_edges, nr * nc):
            raise ValueError("not a union of complete bipartite components")
        self.d = d
        self.missing = int(nr[nc == 0].sum())
        groups = {}
        order = np.lexsort((cols, rows, ra[rows]))
        pos = np.r_[0, n_edges.cumsum()]
        for i in np.flatnonzero(n_edges):
            groups.setdefault((nr[i], nc[i]), []).append(order[pos[i]:pos[i+1]])
        self.groups = [np.array(g).reshape(-1, a, b) for (a, b), g in groups.items()]

    def rho(self, z, zc):
        mats = [z[ids] for ids in self.groups]
        return [(m, m @ zc[ids].swapaxes(-1, -2)) for m, ids in zip(mats, self.groups)]

    def grad(self, z, rho):
        g = np.empty_like(z)
        for ids, (m, r) in zip(self.groups, rho):
            g[ids] = (4*self.d)*(r @ m)
        return g

    def defect(self, rho):
        f = self.missing
        for _, r in rho:
            rr = self.d * r
            k = np.arange(rr.shape[-1])
            rr[:, k, k] -= 1
            f += (rr.real**2 + rr.imag**2).sum()
        return f / self.d


class Evaluator:
    def __init__(self, words, problem=P):
        self.problem = problem
        self.words = words
        self.cuts = []
        for a, b in problem.cuts:
            rows, cols = pack(words, a), pack(words, b)
            try:
                cut = BlockCut(rows, cols, problem.D)
            except ValueError:
                cut = SparseCut(rows, cols, problem.D)
            self.cuts.append(cut)

    def values(self, z):
        zc = z.conj()
        rs = [a.rho(z, zc) for a in self.cuts]
        return np.array([a.defect(r) for a, r in zip(self.cuts, rs)]), rs

    def grads(self, z, fs, rs, ids):
        return np.array([self.cuts[i].grad(z, rs[i]) - 4*(1+fs[i])*z for i in ids])

    def state(self, z):
        state = np.zeros(65536, np.complex128)
        state[self.words] = normalized(z)
        return state.reshape(self.problem.shape)


def normalized(z):
    return z / np.linalg.norm(z)


def fingerprint(words, z):
    zc = z.conj()
    defects = []
    for a in TRIPLES:
        rows, cols = pack(words, a), pack(words, [i for i in range(8) if i not in a])
        m = csr_matrix((z, (rows, cols)), shape=(64, 1024))
        rho = m @ csr_matrix((zc, (cols, rows)), shape=(1024, 64))
        residual = rho.toarray()*64 - np.eye(64)
        defect = float(np.sum(np.abs(residual)**2) / 64)
        if defect > 1e-8:
            defects.append([list(a), defect])
    return defects


def zero_pattern(words):
    failures = []
    for a, b in P.cuts:
        rows, cols = pack(words, a), pack(words, b)
        m, n, rl, cl = pattern_components(rows, cols, 256)
        missing = bool(np.any(np.bincount(rows, minlength=256) == 0)
                       or np.any(np.bincount(cols, minlength=256) == 0))
        one = []
        for left, right in ((m, m.T), (m.T, m)):
            gram = (left @ right).tocoo()
            one.append(int(np.count_nonzero((gram.row < gram.col) & (gram.data == 1))))
        nonsquare = int(np.count_nonzero(np.bincount(rl, minlength=n) != np.bincount(cl, minlength=n)))
        if missing or sum(one) or nonsquare:
            failures.append([a, missing, one, nonsquare])
    return failures


def start(words, kind, seed):
    rng = np.random.default_rng(seed)
    if kind < 2:
        if kind == 0:
            coord = (words[:, None] >> np.arange(16)) & 1
            d = 2
        else:
            coord = (words[:, None] >> np.arange(0, 16, 2)) & 3
            d = 4
        poly = coord @ rng.integers(d, size=coord.shape[1])
        for i, j in it.combinations(range(coord.shape[1]), 2):
            poly += rng.integers(d) * coord[:, i] * coord[:, j]
        return normalized(np.array([1, -1] if d == 2 else [1, 1j, -1, -1j],
                                   np.complex128)[poly % d])
    if kind == 2:
        return normalized(np.exp(2j*np.pi*rng.random(len(words))))
    return normalized(rng.normal(size=len(words)) + 1j*rng.normal(size=len(words)))


class StageEnded(Exception):
    pass


def fit(e, z, track, deadline, tiny=False):
    def check(limit):
        if time.monotonic() >= limit:
            raise StageEnded

    last = [z]
    counts = {"lbfgs": 0, "epigraph": 0, "lbfgs_per_temperature": [0]*4}
    cached = [None, None]
    start_time = time.monotonic()
    smooth_end = start_time + 0.75*(deadline - start_time)

    def stats():
        return {**counts, "lbfgs_per_temperature": counts["lbfgs_per_temperature"].copy()}

    def fun(x, beta):
        check(phase_end)
        raw = x.view(np.complex128)
        n = np.linalg.norm(raw)
        q = raw / n
        fs, rs = e.values(q)
        cached[:] = x.copy(), fs
        g = np.einsum("i,ij->j", softmax(beta*fs), e.grads(q, fs, rs, range(35)))
        return logsumexp(beta*fs)/beta, (g/n).view(np.float64)

    def step(x):
        counts["lbfgs"] += 1
        counts["lbfgs_per_temperature"][phase] += 1
        last[0] = normalized(x.view(np.complex128))
        track(last[0], stats(), cached[1] if np.array_equal(x, cached[0]) else None)

    for phase, beta in enumerate((50, 150, 500, 2000)):
        phase_end = time.monotonic() + (smooth_end-time.monotonic())/(4-phase)
        try:
            x = minimize(fun, last[0].view(np.float64), args=(beta,), jac=True,
                         method="L-BFGS-B", callback=step,
                         options={"maxiter": 1 if tiny else 100, "ftol": 1e-12,
                                  "gtol": 1e-9, "maxls": 20})
            last[0] = normalized(x.x.view(np.complex128))
        except StageEnded:
            counts["time_limited"] = True
    z = last[0]
    try:
        tau = 0.25
        for _ in range(2 if tiny else 200):
            check(deadline)
            fs, rs = e.values(z)
            top = float(fs.max())
            ids = np.flatnonzero(fs >= top - 0.025)
            gs = e.grads(z, fs, rs, ids)
            matrix = (gs @ gs.conj().T).real
            offsets = fs[ids]-top
            # Dual of the linearized epigraph step with a quadratic trust penalty.
            def dual(p):
                g = tau * (matrix @ p)
                return 0.5*(p @ g) - p @ offsets, g - offsets
            eq = {"type": "eq", "fun": lambda p: p.sum()-1, "jac": lambda p: np.ones_like(p)}
            p = minimize(dual, np.full(len(ids), 1/len(ids)), method="SLSQP", jac=True,
                         bounds=[(0., 1.)]*len(ids), constraints=eq,
                         options={"maxiter": 35, "ftol": 1e-11}).x
            direction = -(p @ gs)
            if np.linalg.norm(direction) < 1e-8:
                break
            accepted = False
            for j in range(12):
                check(deadline)
                t = tau * 0.5**j
                q = normalized(z + t*direction)
                fq = e.values(q)[0]
                if fq.max() < top - 1e-13:
                    z = last[0] = q
                    counts["epigraph"] += 1
                    track(z, stats(), fq)
                    tau = min(0.5, 1.5*t)
                    accepted = True
                    break
            if not accepted:
                break
    except StageEnded:
        counts["time_limited"] = True
    return last[0], counts


def diagnose():
    folder = ROOT / "notes" / "aletheia" / "36426e0b-0034-4477-afa5-8711502fdc9b"
    sys.path.insert(0, str(folder))
    old = {k: os.environ[k] for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS")}
    try:
        from model import CLS, encode as record_encode, vals
    finally:
        os.environ.update(old)
        sys.path.pop(0)
    words = np.flatnonzero(CLS == 0).astype(np.int32)
    dims, status, distance, dual_distance = verify(words, require_perfect=False)
    natural = four_masks(IDENTITY.reshape(1, 16))[0]
    translated = words ^ words[0]
    span = rank(translated)
    assert span >= 11
    record = record_encode(vals()).reshape(P.shape)
    q = normalized(record.ravel()[words])
    scores = {"model_score": P.metrics(record)["max_err"],
              "restricted_score": P.metrics(Evaluator(words).state(q))["max_err"]}
    return (words, q), {
        "affine_binary_11": span == 11, "rank_kernel": dims, "distance": distance,
        "dual_distance": dual_distance if span == 11 else None,
        "weight8_dual_words": np.flatnonzero(status == 2).tolist() if span == 11 else None,
        "natural_pairing_oa": all((np.bincount(pack(words, a), minlength=256) == 8).all()
                                  and (np.bincount(pack(words, b), minlength=256) == 8).all()
                                  for a, b in P.cuts),
        "nonzero_w8_on_natural_cut_masks": int(np.count_nonzero(status[natural])),
        **scores,
    }


def controls():
    code = linear_code()
    ms = matchings(8)
    rng = np.random.default_rng(14)
    pairs16 = np.array([rng.permutation(16) for _ in range(32)], dtype=np.uint8)
    match = classify(pairs16, verify(code)[1])
    assert len(ms) == len(np.unique(matching_keys(ms))) == 105
    words = encode(code, pairs16[np.flatnonzero(match == 0)[0]].reshape(8, 2))
    rng = np.random.default_rng(14)
    z = normalized(rng.normal(size=len(words)) + 1j*rng.normal(size=len(words)))
    e = Evaluator(words)
    measurements = []
    for _ in range(3):
        t = time.perf_counter()
        f, rs = e.values(z)
        g = e.grads(z, f, rs, range(35))
        measurements.append((time.perf_counter() - t)*1000)
    generic = [SparseCut(pack(words, a), pack(words, b), P.D) for a, b in P.cuts]
    generic_rhos = [a.rho(z, z.conj()) for a in generic]
    other = np.array([a.defect(r) for a, r in zip(generic, generic_rhos)])
    other_grad = np.array([a.grad(z, r)-4*(1+f[i])*z
                           for i, (a, r) in enumerate(zip(generic, generic_rhos))])
    crosserr = float(np.max(np.abs(other - f)))
    crossgrad = float(np.max(np.abs(other_grad - g)))
    assert max(crosserr, crossgrad) < 1e-12
    ref = P.cut_errors(e.state(z))
    official = P.metrics(e.state(z))["max_err"]
    residual = float(np.max(np.abs(np.sqrt(f) - ref)))
    assert residual <= 1e-12 and abs(float(np.sqrt(f.max())) - official) <= 1e-12
    dz = normalized(rng.normal(size=len(words)) + 1j*rng.normal(size=len(words)))
    h = 1e-5
    numeric = (e.values(normalized(z+h*dz))[0] - e.values(normalized(z-h*dz))[0])/(2*h)
    analytical = (g @ dz.conj()).real
    grad = float(np.max(np.abs(numeric - analytical)))
    assert grad < 1e-8

    # AME(4,4) from the two orthogonal GF(4) Latin squares.
    gf4_double = [0, 2, 3, 1]
    small = np.array([(a << 6) | (b << 4) | ((a ^ b) << 2) | (a ^ gf4_double[b])
                      for a, b in it.product(range(4), repeat=2)]) << 8
    p4 = Problem(4, 4)
    flat = np.full(16, 0.25, dtype=np.complex128)
    sparse4 = Evaluator(small, p4).values(flat)[0]
    state4 = np.zeros(256, dtype=np.complex128)
    state4[small >> 8] = flat
    assert np.max(sparse4) <= 1e-24 and p4.metrics(state4.reshape(p4.shape))["max_err"] <= 1e-12
    record, diag = diagnose()
    assert abs(diag["model_score"] - C) <= 1e-12
    return record, {"max_error_discrepancy": residual, "directional_derivative_residual": grad,
                    "generic_sparse_crosscheck": crosserr,
                    "generic_gradient_crosscheck": crossgrad,
                    "value_and_gradient_ms": float(np.median(measurements)),
                    "AME44_sparse_error_sq": float(sparse4.max()),
                    "CLS0_diagnostic": diag}


def independent(state):
    q = normalized(state).reshape(P.shape)
    a = P.cut_errors(q)
    b = []
    for cut in P.cuts:
        m = P.flatten(q, cut)
        vals = np.linalg.eigvalsh(m @ m.conj().T)
        b.append(float(np.linalg.norm(256*vals - 1)/16))
    score = P.metrics(q)["max_err"]
    assert np.max(np.abs(a - b)) < 1e-10 and abs(a.max()-score) < 1e-12
    return score, a.tolist(), b


def npy(state):
    buf = io.BytesIO()
    np.save(buf, state, allow_pickle=False)
    return buf.getvalue()


class Recorder:
    def __init__(self, folder):
        self.path = folder
        self.t0 = time.monotonic()
        self.best = float("inf")
        self.best_sparse = float("inf")
        self.endpoint_rows = []
        self.hit = 0
        self.last_checkpoint = self.t0
        self.controls = {}
        self.code_rows = []
        self.census_rows = []
        self.orbits = []
        self.screen_rows = []
        self.stage = "controls"
        if (folder / "best.json").exists():
            self.best = self.best_sparse = json.loads((folder / "best.json").read_text())["max_err"]
        while (folder / f"below_incumbent_{self.hit + 1}.npy").exists():
            self.hit += 1

    def line(self, row):
        row = {**row, "wall_seconds": time.monotonic()-self.t0}
        with (self.path / "progress.jsonl").open("a", encoding="utf-8") as f:
            f.write(json.dumps(row) + "\n")

    def summary(self):
        self.last_checkpoint = time.monotonic()
        endpoints = self.endpoint_rows
        n = len(endpoints)
        best = {}
        for r in endpoints:
            ident = r["id"]
            if ident not in best or r["max_err"] < best[ident]["max_err"]:
                best[ident] = r
        aggregate = {}
        for row in self.census_rows:
            group = f'{row["family"]}/{row["coverage"]}'
            dst = aggregate.setdefault(group, {})
            for k in ("tested", "oa", "surjective_only", "not_surjective"):
                dst[k] = dst.get(k, 0) + row[k]
        cls = self.controls.get("CLS0_diagnostic", {})
        exact_linear_passes = next((r["oa"] for r in self.census_rows
                                   if r["id"] == 0 and r["coverage"] == "all"), None)
        short_controls = {k: v for k, v in self.controls.items() if k != "CLS0_diagnostic"}
        scores = [r["max_err"] for r in endpoints]
        hist = np.histogram(scores, bins=[0., C-1e-6, C+1e-6, .50, .55, .60, .70, .85, 1., 16.])[0].tolist()
        mk_triples = {(0, 5, 7), (1, 2, 3), (1, 4, 5), (3, 6, 7),
                      (0, 1, 6), (0, 3, 4), (2, 4, 7), (2, 5, 6)}
        mk = sum(abs(r["max_err"] - C) <= 1e-6
                 and {tuple(a) for a, _ in r["fingerprint"]} == mk_triples for r in endpoints)
        text = ["# H14 finite-search summary", f"Stage: {self.stage}",
                f"Controls: `{json.dumps(short_controls)}`", f"CLS0 diagnostic: `{json.dumps(cls)}`",
                f"Codes verified: {len(self.code_rows)}; distinct (rank, kernel) pairs: "
                f"{sorted(set(tuple(r['rank_kernel']) for r in self.code_rows))}.",
                f"Pairing counts (each scope counted exactly): `{json.dumps(aggregate)}`.",
                f"Linear AGL orbits recorded: {len(self.orbits)}; "
                f"matchings represented: {sum(x['size'] for x in self.orbits)}.",
                f"Linear exact zero-pattern passes for the full census: {exact_linear_passes}. "
                "In a surjective linear cut, each row's neighbors are a coset of the column fiber, "
                "hence rows have either identical or disjoint neighbors. Surjectivity on both "
                "sides makes every component K(8,8), and no non-surjective linear cut passes.",
                f"Explicit zero-pattern screens for retained supports: {len(self.screen_rows)}; "
                f"passes: {sum(not r['failures'] for r in self.screen_rows)}. "
                "The explicit nonlinear screen counts the fitting pool, not the full matching census.",
                f"Endpoints: {n}; MK score and triple fingerprint matches: {mk}; independently confirmed hits: {self.hit}.",
                f"Histogram, edges [0, c-1e-6, c+1e-6, .50, .55, .60, .70, .85, 1, 16]: {hist}.",
                f"Best in family (including starts/iterates): {self.best}.",
                "Only a finite search; no numerical floor here proves non-existence.",
                "## Best endpoints per support"]
        for r in best.values():
            text.append(f"- `{r['id']}` ({r['start_type']}): max {r['max_err']:.16g}; "
                        f"mean {r['mean_err']:.16g}; triple defects `{json.dumps(r['fingerprint'])}`.")
        write(self.path / "summary.md", ("\n\n".join(text) + "\n").encode())

    def checkpoint(self):
        if time.monotonic() - self.last_checkpoint >= 60:
            self.summary()

    def evaluate(self, e, z, meta, kind, cached_f=None, diagnostic=False):
        z = normalized(z)
        errors = np.sqrt(np.maximum(0, e.values(z)[0] if cached_f is None else cached_f))
        sparse_max = float(errors.max())
        if kind == "iterate" and not (
            (not diagnostic and sparse_max < self.best_sparse) or self.hit_needed(sparse_max)
        ):
            self.checkpoint()
            return
        state = e.state(z)
        score = P.metrics(state)["max_err"]
        assert abs(score - sparse_max) < 1e-12
        p = None
        if (kind == "endpoint" and score < .6) or self.hit_needed(score):
            p, a, b = independent(state)
            assert abs(score-p) < 1e-12
        order = np.argsort(-errors, kind="stable")[:5]
        row = {**meta, "kind": kind, "max_err": score, "mean_err": float(errors.mean()),
               "five_largest": [[P.cuts[i][0], float(errors[i])] for i in order],
               "fingerprint": fingerprint(e.words, z), "independently_rescored": p is not None}
        if p is not None:
            row["independent_residual"] = float(np.max(np.abs(np.array(a)-b)))
        if not diagnostic and score < self.best:
            official_errors = a if p is not None else P.cut_errors(state).tolist()
            data = npy(state)
            self.best, self.best_sparse = score, sparse_max
            write(self.path / "best_state.npy", data)
            js(self.path / "best.json", {**row, "cut_errors": official_errors,
                                         "sha256": hashlib.sha256(data).hexdigest()})
        if p is not None and max(p, max(b)) < C - 1e-6 and not diagnostic:
            self.hit += 1
            stem = f"below_incumbent_{self.hit}"
            data = npy(state)
            write(self.path / (stem + ".npy"), data)
            js(self.path / (stem + ".json"),
               {**row, "cut_errors": a, "eigenvalue_cut_errors": b,
                "words": e.words.tolist(),
                "amplitude_hex": [[float(x.real).hex(), float(x.imag).hex()]
                                  for x in state.ravel()[e.words]],
                "sha256": hashlib.sha256(data).hexdigest()})
            marker = " — numerical AME candidate" if p < 1e-9 else ""
            with (self.path / "HIT.md").open("a", encoding="utf-8") as f:
                f.write(f"- {stem}: max error {p:.17g}; eigenspectrum max {max(b):.17g}{marker}\n")
        self.line(row)
        if kind == "endpoint":
            self.endpoint_rows.append(row)
        self.checkpoint()

    def hit_needed(self, err):
        return err < C - 1e-6 and err < self.best_sparse - 2e-14


def census(rec, codes, ms, deadline, tiny):
    results = []
    full_cache = {}
    rng = np.random.default_rng(14)
    chooser = np.random.default_rng(14)
    for code in codes:
        if time.monotonic() >= deadline:
            break
        i, family, words, f, dims, status = code
        full = i <= 30
        key = status.tobytes()
        if full:
            indices = None
            if key not in full_cache:
                full_cache[key] = classify(ms, status)
            result = full_cache[key]
        else:
            indices = rng.choice(len(ms), min(300 if tiny else 50000, len(ms)), replace=False)
            if key in full_cache:
                result = full_cache[key][indices]
            else:
                result = classify(ms[indices], status)
        nums = np.bincount(result, minlength=3)
        row = {"id": i, "family": family, "rank_kernel": dims,
               "coverage": ("smoke-prefix" if tiny else "all") if full else "sample",
               "tested": int(len(result)), "oa": int(nums[0]), "surjective_only": int(nums[1]),
               "not_surjective": int(nums[2])}
        rec.census_rows.append(row)
        rec.line({"kind": "pairing-census", **row})
        survivors = []
        for category in (0, 1):
            hits = np.flatnonzero(result == category)
            if len(hits):
                selected = chooser.choice(hits, size=min(3, len(hits)), replace=False)
                survivors.extend((int(indices[j] if indices is not None else j), category)
                                 for j in selected)
        results.append((code, survivors))
        rec.checkpoint()
    if results:
        code = results[0][0]
        linear = full_cache[code[-1].tobytes()]
        if not tiny:
            for representative, size in affine_reps(ms, linear == 0, deadline):
                rec.orbits.append({"index": representative, "size": size})
                rec.checkpoint()
        if rec.orbits and sum(x["size"] for x in rec.orbits) == int(np.count_nonzero(linear == 0)):
            rec.line({"kind": "exact-linear-AGL-orbit-census", "count": len(rec.orbits)})
        if rec.orbits:
            results[0] = (code, [(x["index"], 0) for x in rec.orbits[:10]])
    js(rec.path / "pairing_census.json", rec.census_rows)
    js(rec.path / "linear_orbits.json", rec.orbits)
    return results


def select(rec, results, ms, deadline, tiny):
    oa, surj, linear = [], [], []
    tested = set()

    def screen(code, idx, category):
        i, family, words, f, dims, _ = code
        pairs = ms[idx].reshape(8, 2)
        labels = encode(words, pairs).astype(np.int32)
        failures = zero_pattern(labels)
        if category == 0:
            assert all(np.all(np.bincount(pack(labels, a), minlength=256) == 8)
                       and np.all(np.bincount(pack(labels, b), minlength=256) == 8)
                       for a, b in P.cuts)
        else:
            projections = [np.bincount(pack(labels, cut), minlength=256)
                           for a, b in P.cuts for cut in (a, b)]
            assert all(np.all(p > 0) for p in projections) and any(np.any(p != 8) for p in projections)
        meta = {"id": f"c{i}-m{idx}", "code": i, "family": family,
                "code_f": f, "rank_kernel": dims, "pairing": pairs.tolist(),
                "pairing_index": idx, "oa": category == 0, "failures": failures}
        rec.line({"kind": "zero-pattern", **meta})
        rec.screen_rows.append(meta)
        rec.checkpoint()
        return labels, meta

    # Screen a spread of distinct invariants before filling the bounded pool.
    candidates = [(code, idx, cat) for code, survivors in results for idx, cat in survivors]
    seen_dims = set()
    groups = []
    for code, idx, cat in candidates:
        if code[0] and cat == 0 and code[4] not in seen_dims:
            groups.append((code, idx, cat))
            seen_dims.add(code[4])
    groups += [x for x in candidates if x[0][0] == 0]
    groups += [x for x in candidates if x[0][0] and x[2] == 0]
    groups += [x for x in candidates if x[2] == 1]
    for code, idx, cat in groups:
        if time.monotonic() >= deadline:
            break
        key = (code[0], idx)
        if key in tested:
            continue
        tested.add(key)
        bucket = linear if not code[0] else oa if cat == 0 else surj
        if len(bucket) >= (2 if tiny else 10 if not code[0] else 30):
            continue
        bucket.append(screen(code, idx, cat))
    js(rec.path / "zero_patterns.json", rec.screen_rows)
    keys = set()
    distinct, rest = [], []
    for x in sorted(oa, key=lambda v: bool(v[1]["failures"])):
        d = tuple(x[1]["rank_kernel"])
        if d not in keys and not x[1]["failures"]:
            distinct.append(x)
            keys.add(d)
        else:
            rest.append(x)
    # Reserve time for an annealed solve and an epigraph polish on each of four starts.
    surj.sort(key=lambda v: bool(v[1]["failures"]))
    ms_per_eval = rec.controls["value_and_gradient_ms"]
    cap = 1 if tiny else min(40, max(8, int(900 / (4 * max(10, 2 + 550*ms_per_eval/1000)))))
    weighted_slots = min(len(surj), max(1, cap//4))
    linear_slots = min(len(linear), 10, max(1, cap-len(distinct)-weighted_slots))
    ordered = distinct + linear[:linear_slots] + surj[:weighted_slots] + rest
    ordered += linear[linear_slots:] + surj[weighted_slots:]
    return ordered[:cap]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--linear-control", action="store_true")
    args = parser.parse_args()
    tiny = args.smoke or args.linear_control
    path = HERE / "smoke" if tiny else HERE
    path.mkdir(exist_ok=True)
    rec = Recorder(path)
    hard = rec.t0 + (50 if tiny else 42*60)
    try:
        if args.linear_control:
            rec.stage = "linear-control"
            ms = matchings(16)
            assert len(ms) == 2027025 and len(np.unique(matching_keys(ms))) == len(ms)
            status = verify(linear_code())[1]
            out = classify(ms, status)
            mobius = 2027025 - 15*105**2 + 2*35*3**4 - 8*15
            assert np.bincount(out, minlength=3).tolist() == [mobius, 0, len(ms)-mobius]
            orbits = list(affine_reps(ms, out == 0, hard-2))
            assert len(orbits) == 18 and sum(size for _, size in orbits) == 1867200
            assert all(not zero_pattern(encode(linear_code(), ms[i].reshape(8, 2))) for i, _ in orbits)
            js(path / "linear_control.json",
               {"tested": len(ms), "oa_and_zero_pattern": 1867200,
                "surjective_only": 0, "not_surjective": 159825,
                "orbits": orbits, "elapsed": time.monotonic()-rec.t0})
            return 0
        record, rec.controls = controls()
        rec.line({"kind": "controls", **rec.controls})
        js(path / "controls.json", rec.controls)
        rec.stage = "codes"
        data = [(0, "extended-Hamming", linear_code(), None)]
        data.extend((i, *x) for i, x in enumerate(it.islice(nonlinear_codes(), 350), 1)
                    if not tiny or i in (1, 2, 301, 302))
        codes = []
        for i, family, words, f in data:
            dims, status, distance, dual = verify(words)
            row = {"id": i, "family": family, "rank_kernel": dims, "f": f,
                   "distance": distance, "dual_distance": dual,
                   "w8": int(np.count_nonzero(status)), "w8_saturated": int(np.count_nonzero(status == 2))}
            rec.code_rows.append(row)
            rec.line({"kind": "verified-code", **row})
            codes.append((i, family, words, f, dims, status))
            rec.checkpoint()
        assert len(codes) == (5 if tiny else 351)
        assert codes[0][4] == (11, 11) and np.count_nonzero(codes[0][5] == 2) == 30
        js(path / "codes.json", rec.code_rows)
        rec.stage = "pairing-census"
        if tiny:
            ms = np.array([np.random.default_rng(j).permutation(16) for j in range(1000)], np.uint8)
            assert len(matchings(8)) == len(np.unique(matching_keys(matchings(8)))) == 105
        else:
            ms = matchings(16)
            assert len(ms) == 2027025
        rows = classify(ms[:1000], codes[0][-1])
        assert all((r == 0) == (rank(m[::2] ^ m[1::2]) == 4) for r, m in zip(rows, ms[:1000]))
        rec.summary()
        results = census(rec, codes, ms, min(hard, time.monotonic()+(12 if tiny else 720)), tiny)
        assert results
        rec.stage = "zero-pattern-screen"
        supports = select(rec, results, ms, min(hard, time.monotonic()+(10 if tiny else 180)), tiny)
        assert supports
        js(rec.path / "supports.json", [meta for _, meta in supports])
        diagnostic = Evaluator(record[0])
        rec.evaluate(diagnostic, record[1],
                     {"id": "CLS0", "family": "incumbent-restriction", "start_type": "diagnostic"},
                     "start", diagnostic=True)
        rec.stage = "amplitudes"
        rec.summary()
        end = min(hard - 2, time.monotonic() + (25 if tiny else 15*60))
        total = len(supports)*4
        for i, (labels, meta) in enumerate(supports):
            if time.monotonic() >= end:
                break
            e = Evaluator(labels)
            for k, name in enumerate(STARTS):
                if time.monotonic() >= end:
                    break
                deadline = min(end, time.monotonic() + (end - time.monotonic())/(total - 4*i-k))
                info = {**meta, "start_type": name, "seed": k+1,
                        "temperatures": [50, 150, 500, 2000], "start_budget_seconds": deadline-time.monotonic()}
                z = start(labels, k, k+1)
                rec.evaluate(e, z, info, "start")
                q, counts = fit(e, z, lambda z, counts, fs: rec.evaluate(
                    e, z, {**info, **counts}, "iterate", cached_f=fs), deadline, tiny)
                rec.evaluate(e, q, {**info, **counts}, "endpoint")
        if tiny:
            assert len(rec.endpoint_rows) == 4
            assert all(r["lbfgs_per_temperature"] == [1]*4 for r in rec.endpoint_rows)
            assert sum(r["epigraph"] for r in rec.endpoint_rows) > 0
            probe = start(supports[0][0], 3, 4)
            exact_score, _, _ = independent(Evaluator(supports[0][0]).state(probe))
            rec.line({"kind": "independent-control", "max_err": exact_score})
        rec.stage = "complete"
        return 0
    except Exception:
        rec.line({"kind": "error", "error": traceback.format_exc(), "stage": rec.stage})
        return 1
    finally:
        if not args.linear_control:
            rec.summary()


if __name__ == "__main__":
    sys.exit(main())
