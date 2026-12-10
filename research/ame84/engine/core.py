"""Core utilities for AME(n, d) search.

A state psi is a complex array of shape (d,)*n with unit norm. It is AME iff for every subset S of
k = n // 2 parties the flattening M_S (d^k x d^(n-k)) satisfies d^k * M_S M_S^dagger = I.
"""
from __future__ import annotations

import itertools
import numpy as np


class Problem:
    def __init__(self, n: int, d: int):
        self.n, self.d = n, d
        self.k = n // 2
        self.D = d ** self.k
        subsets = [c for c in itertools.combinations(range(n), self.k)]
        if n % 2 == 0:
            # S and its complement give the same condition when n is even.
            subsets = [c for c in subsets if 0 in c]
        self.cuts = [(list(c), [j for j in range(n) if j not in c]) for c in subsets]
        self.shape = (d,) * n
        # Declared warm start (README rule W): set by the runner from AME_INIT; strategies may start from it.
        self.init_state = None
        self.init_from = None

    def random_state(self, rng: np.random.Generator) -> np.ndarray:
        psi = rng.normal(size=self.shape) + 1j * rng.normal(size=self.shape)
        return psi / np.linalg.norm(psi)

    def flatten(self, psi: np.ndarray, cut) -> np.ndarray:
        S, Sc = cut
        return psi.transpose(S + Sc).reshape(self.D, -1)

    def unflatten(self, M: np.ndarray, cut) -> np.ndarray:
        S, Sc = cut
        inv = np.argsort(S + Sc)
        return M.reshape(self.shape).transpose(inv)

    def project_cut(self, psi: np.ndarray, cut) -> np.ndarray:
        """Nearest (Frobenius) state whose flattening across `cut` is a scaled isometry."""
        M = self.flatten(psi, cut)
        U, _, Vh = np.linalg.svd(M, full_matrices=False)
        return self.unflatten((U @ Vh) / np.sqrt(self.D), cut)

    def cut_errors(self, psi: np.ndarray) -> np.ndarray:
        """Per-cut error ||D * M M^dagger - I||_F / sqrt(D); zero iff that cut is maximally mixed."""
        psi = psi / np.linalg.norm(psi)
        errs = np.empty(len(self.cuts))
        eye = np.eye(self.D)
        for i, cut in enumerate(self.cuts):
            M = self.flatten(psi, cut)
            errs[i] = np.linalg.norm(self.D * (M @ M.conj().T) - eye) / np.sqrt(self.D)
        return errs

    def metrics(self, psi: np.ndarray) -> dict:
        e = self.cut_errors(psi)
        return {"max_err": float(e.max()), "mean_err": float(e.mean()), "min_err": float(e.min())}


# Known existence facts used to validate strategies (Huber-Wyderka table and OQP35).
VALIDATION = [
    (4, 2, False),
    (5, 2, True),
    (6, 2, True),
    (7, 2, False),
    (4, 3, True),
    (6, 4, True),
    # Added by meta-review round 1:
    # AME(4,4) exists (pair of orthogonal Latin squares of order 4 / [4,2,3]_4 Reed-Solomon code;
    #   Helwig et al. PRA 86, 052335 (2012); Huber-Wyderka AME table). Not a product of d=2 AME states,
    #   since AME(4,2) does not exist, so it is a genuine d=4 positive case.
    (4, 4, True),
    # AME(8,2) does not exist (Rains, IEEE TIT 45, 266 (1999): no [[8,0,5]]_2; Huber-Guehne-Siewert PRL 118,
    #   200502 (2017)). Negative case with the same 35-cut geometry as the (8,4) target.
    (8, 2, False),
    # AME(8,3) does not exist (shadow inequalities; Huber-Wyderka AME table, checked 2026-12-10). Second negative
    #   case with the 35-cut geometry, at odd local dimension.
    (8, 3, False),
]


# Calibration (stopping rule S4, stall review r4): an EXISTING case with the same 8-party / 35-cut geometry.
# AME(8,5) exists (stabilizer and classical-MDS constructions; Huber-Wyderka AME table). State dim 5^8 = 390625,
# cuts are 625x625, so run it with a generous budget (long-run queue if needed).
CALIBRATION = [
    (8, 5, True),
]

# Informational only (no longer a gate): AME(4,6) exists but is notoriously hard to find numerically
# (Rather et al., PRL 128, 080507 (2022)); 24 calibration runs never solved it (best ~0.087-0.17).
INFORMATIONAL = [
    (4, 6, True),
]
