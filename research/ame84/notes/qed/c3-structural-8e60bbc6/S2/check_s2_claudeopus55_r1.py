"""Checks for lemma S2 (rank-two alternating rewiring).

Part A (computer-assisted exact): the 64x64 matrix
    K_eps = sum_{sigma in S3} sgn(sigma) P_sigma E_eps^{(x)3},  E_eps = (I + eps D)/2,
is identically zero for eps = +1, -1, and so is its 48-term expansion into
I/D labels. Entries are integers or integers/8, computed with Python Fractions.

Part B (numerical sanity control only): for random complex tensors psi in
(C^4)^{(x)8} and random closed diagrams with two kets and two bras, the 48-term
combination evaluates to ~1e-16 relative to the size of the individual terms.
This is NOT part of the proof.
"""
import itertools
from fractions import Fraction

import numpy as np

D = [1, 1, -1, -1]


def sgn(p):
    s = 1
    p = list(p)
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s = -s
    return s


PERMS = list(itertools.permutations(range(3)))


# ---------------- Part A: exact operator identity ----------------
def part_a():
    ok = True
    for eps in (1, -1):
        e = [Fraction(1 + eps * D[x], 2) for x in range(4)]  # diagonal of E_eps
        # K[(b1,b2,b3),(a1,a2,a3)] = sum_sigma sgn * prod_j E[b_{sigma(j)}, a_j]
        maxabs = Fraction(0)
        maxabs_exp = Fraction(0)
        for a in itertools.product(range(4), repeat=3):
            for b in itertools.product(range(4), repeat=3):
                val = Fraction(0)
                val_exp = Fraction(0)
                for s in PERMS:
                    prod = Fraction(1)
                    for j in range(3):
                        prod *= e[a[j]] if b[s[j]] == a[j] else 0
                    val += sgn(s) * prod
                    # 48-term expansion: E = (1/2)(I + eps D) per wire
                    for lab in itertools.product((0, 1), repeat=3):
                        t = Fraction(sgn(s) * eps ** sum(lab), 8)
                        for j in range(3):
                            if b[s[j]] != a[j]:
                                t = 0
                                break
                            t *= D[a[j]] ** lab[j]
                        val_exp += t
                maxabs = max(maxabs, abs(val))
                maxabs_exp = max(maxabs_exp, abs(val_exp))
        print(f"[A] eps={eps:+d}: max |K entry| = {maxabs}, "
              f"max |48-term expansion entry| = {maxabs_exp}")
        ok &= (maxabs == 0 and maxabs_exp == 0)
        # control: the same alternating sum with I instead of E_eps is nonzero
    for (name, diag) in (("I (rank 4)", [1, 1, 1, 1]), ("rank-3 projector", [1, 1, 1, 0])):
        nz = 0
        for a in itertools.product(range(4), repeat=3):
            for b in itertools.product(range(4), repeat=3):
                val = 0
                for s in PERMS:
                    if all(b[s[j]] == a[j] for j in range(3)):
                        val += sgn(s) * diag[a[0]] * diag[a[1]] * diag[a[2]]
                nz += (val != 0)
        print(f"[A] control with {name}: number of nonzero entries = {nz}")
    print("[A] exact identity holds:", ok)
    return ok


# ---------------- Part B: numerical diagram control ----------------
LET = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
Dm = np.diag(np.array(D, dtype=float))
Im = np.eye(4)


def evaluate(psi, edges, nket=2, nbra=2):
    """edges: list of (port_x, port_y, M); port = (vertex, site), vertex in
    ('k',i) or ('b',i). Contraction sum_{x,y} M[y,x] with x at port_x, y at port_y."""
    letter = {}
    ops, subs = [], []
    n = 0
    for (px, py, M) in edges:
        letter[px] = LET[n]
        letter[py] = LET[n + 1]
        ops.append(M)
        subs.append(LET[n + 1] + LET[n])
        n += 2
    for i in range(nket):
        ops.append(psi)
        subs.append("".join(letter[(("k", i), s)] for s in range(8)))
    for i in range(nbra):
        ops.append(psi.conj())
        subs.append("".join(letter[(("b", i), s)] for s in range(8)))
    return np.einsum(",".join(subs) + "->", *ops, optimize="greedy")


def part_b(rng, trials=6):
    worst = 0.0
    for t in range(trials):
        psi = rng.normal(size=(4,) * 8) + 1j * rng.normal(size=(4,) * 8)
        psi /= np.linalg.norm(psi)
        ket_ports = [(("k", i), s) for i in range(2) for s in range(8)]
        bra_ports = [(("b", i), s) for i in range(2) for s in range(8)]
        perm = rng.permutation(16)
        wires = [[ket_ports[k], bra_ports[perm[k]], int(rng.integers(2))] for k in range(16)]
        marked = rng.choice(16, size=3, replace=False)
        mixed = (t % 3 == 2)  # orient one marked wire bra -> ket (general contraction)
        for m in marked:
            wires[m][2] = 0  # marked wires are identity before replacement
        if mixed:
            m = marked[0]
            wires[m][0], wires[m][1] = wires[m][1], wires[m][0]
        unmarked = [(w[0], w[1], Dm if w[2] else Im) for k, w in enumerate(wires) if k not in marked]
        u = [wires[m][0] for m in marked]
        v = [wires[m][1] for m in marked]
        orig = evaluate(psi, unmarked + [(u[j], v[j], Im) for j in range(3)])
        for eps in (1, -1):
            total = 0.0
            scale = 0.0
            for s in PERMS:
                for lab in itertools.product((0, 1), repeat=3):
                    coef = sgn(s) * eps ** sum(lab) / 8
                    es = [(u[j], v[s[j]], Dm if lab[j] else Im) for j in range(3)]
                    val = evaluate(psi, unmarked + es)
                    total += coef * val
                    scale = max(scale, abs(coef * val))
            rel = abs(total) / scale
            worst = max(worst, rel)
            print(f"[B] trial {t} eps={eps:+d} mixed_orientation={mixed}: "
                  f"|original diagram|={abs(orig):.3e}, max|term|={scale:.3e}, "
                  f"|48-term sum|={abs(total):.3e}, ratio={rel:.2e}")
    print(f"[B] worst ratio |sum|/max|term| = {worst:.2e} (numerical control)")
    return worst


if __name__ == "__main__":
    okA = part_a()
    worst = part_b(np.random.default_rng(20261221))
    print("SUMMARY: exact identity", "PASS" if okA else "FAIL",
          "; numerical control", "PASS" if worst < 1e-10 else "FAIL")
