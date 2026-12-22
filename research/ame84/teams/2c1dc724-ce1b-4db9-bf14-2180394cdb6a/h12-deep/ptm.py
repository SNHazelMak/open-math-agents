"""Sparse PTM kernels adapted from round one's h12-layered-ptm/search.py."""
import itertools
import math
import numpy as np
from scipy.linalg import expm
import h12_pilot as pilot
from engine.core import Problem

P = Problem(8, 4)
CUTS = list(itertools.combinations(range(8), 4))
INDEX = {c: i for i, c in enumerate(CUTS)}
BITS = np.arange(15, -1, -1)
IDS = np.arange(65536)
WEIGHT = np.array([i.bit_count() for i in range(256)])[(IDS >> 8) | (IDS & 255)]
PARITY = WEIGHT[:256] % 2


def sample(k, rng):
    # Extend the span only with commuting rows whose entire new coset has weight >=5.
    while True:
        span = np.array([0])
        rows = []
        for _ in range(8-k):
            v = rng.integers(1, 65536, 32*len(span))
            for g in rows:
                v = v[PARITY[((v >> 8) & g) ^ ((g >> 8) & v)] == 0]
            extensions = v[:, None] ^ span
            ok = np.flatnonzero((WEIGHT[extensions] >= 5).all(1))
            if not len(ok):
                break
            rows.append(v[ok[0]])
            span = np.r_[span, extensions[ok[0]]]
        else:
            return (np.array(rows)[:, None] >> BITS) & 1, np.bincount(WEIGHT[span], minlength=9).tolist()


def hexc(S):
    return [f"{v:04x}" for v in S @ (1 << BITS)]


CUT_WORDS = np.array([np.arange(1, 256)[:, None] >> np.arange(8) & 1
                      for _ in CUTS]) @ np.array(
    [[1 << (offset+7-i) for offset in (8, 0) for i in c] for c in CUTS]
)[:, :, None]
CUT_WORDS = CUT_WORDS[:, :, 0]


def labels(words, generators):
    value = np.zeros_like(words)
    for g in generators @ (1 << BITS):
        value = 2*value + PARITY[((words >> 8) & g) ^ ((g >> 8) & words)]
    return value


class Code:
    def __init__(self, S):
        self.S = S
        self.k = 8-len(S)
        self.words = CUT_WORDS[labels(CUT_WORDS, S) == 0].reshape(70, (1 << self.k)-1)
        self.E = None

    def prepare(self):
        self.x, self.z = pilot.logicals(self.S)
        self.A = np.sort(labels(self.words, np.vstack((self.z, self.x))), axis=1)

    def signature(self):
        # Coset minima identify logical labels before choosing an encoder.
        span = np.r_[0, pilot.span(self.S) @ (1 << BITS)]
        reps = (self.words[:, :, None] ^ span).min(axis=2)
        ids = np.unique(reps, return_inverse=True)[1].reshape(reps.shape)
        mask = np.zeros((70, 4**self.k), dtype=np.int16)
        mask[np.arange(70)[:, None], ids] = 1
        intersections = mask @ mask.T
        return tuple(sorted(map(bytes, np.sort(intersections.astype('u1'), axis=1))))

    def encoder(self):
        if self.E is None:
            self.E = pilot.encoder(self.S, self.x, self.z)
        return self.E


class Pair:
    def __init__(self, u, v, pi):
        self.u, self.v, self.pi = u, v, pi
        self.k = k = u.k
        self.K = K = 1 << k
        self.a = u.A[:35]
        self.b = v.A[[INDEX[tuple(sorted(pi[list(c)]))] for c in pilot.CUTS]]
        ids, inverse = np.unique((self.a[:, :, None]*K**2 + self.b[:, None, :]).ravel(),
                                 return_inverse=True)
        self.cells = inverse.reshape(35, -1)
        self.ca, b = divmod(ids, K*K)
        bs, self.cb = np.unique(b, return_inverse=True)
        j = np.arange(K)
        self.bj = j ^ (bs[:, None] >> k)
        self.bp = (1j**WEIGHT[(bs >> k) & bs & (K-1)])[:, None] * (1-2*PARITY[self.bj & bs[:, None]])
        self.aj = j ^ (self.ca[:, None] >> k)
        self.ap = (1j**WEIGHT[(self.ca >> k) & self.ca & (K-1)])[:, None] * (1-2*PARITY[j & self.ca[:, None]])
        self.lookup = (self.cb[:, None]*K + j)*K + self.aj
        self.size = len(bs)*K*K
        self.params = dict(k=k, U=hexc(u.S), V=hexc(v.S), pi=pi.tolist())
        self.best = np.inf

    def state(self, W):
        ev = self.v.encoder().reshape((2,)*8 + (self.K,)).transpose((*self.pi, 8)).reshape(256, self.K)
        matrix = self.u.encoder() @ (ev @ W).T / math.sqrt(self.K)
        return matrix.reshape((2,)*16).transpose(*[x for i in range(8) for x in (i, i+8)]).reshape(P.shape)

    def evaluate(self, W):
        BW = self.bp[:, :, None] * W[self.bj]
        M = W.conj().T @ BW
        T = np.einsum("ij,ij->i", self.ap, M.ravel()[self.lookup]).real / self.K
        return (T*T)[self.cells].sum(axis=1), T, BW

    def grad(self, W, weights, T, BW):
        g = T * np.bincount(self.cells.ravel(), np.repeat(weights, self.cells.shape[1]), minlength=len(T))
        values = (g[:, None]*self.ap.conj()).ravel()
        idx = self.lookup.ravel()
        N = (np.bincount(idx, values.real, minlength=self.size) +
             1j*np.bincount(idx, values.imag, minlength=self.size)).reshape(BW.shape)
        G = (4/self.K)*(BW @ N).sum(axis=0)
        H = W.conj().T @ G
        return (H-H.conj().T)/2

    def report(self):
        e, T, _ = self.evaluate(self.W)
        return dict(**self.params, formula=self.best, active=np.flatnonzero(e.max()-e < 1e-4).tolist(),
                    nonzero=int(np.count_nonzero(abs(T) > .05)), cells=len(T),
                    W_real=self.W.real.tolist(), W_imag=self.W.imag.tolist())

def haar(K, rng):
    Q, R = np.linalg.qr(rng.standard_normal((K, K)) + 1j*rng.standard_normal((K, K)))
    return Q * (np.diag(R) / abs(np.diag(R)))


def perturb(W, eps, rng):
    H = rng.standard_normal(W.shape) + 1j*rng.standard_normal(W.shape)
    return W @ expm(1j*eps*(H+H.conj().T)/math.sqrt(2*len(W)))


def smooth(e, beta):
    w = np.exp(beta*(e-e.max()))
    return e.max()+np.log(w.sum())/beta, w/w.sum()


