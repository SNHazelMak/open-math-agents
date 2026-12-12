"""Team analytic r8: symmetry-reduced DPS(4)+PPT(2|2) relaxation of the l0-perp local variance.

Moment formulation (equivalent to Y on Sym^4 with Y^Gamma >= 0 across the 2|2 cut):
  L is a linear functional on bidegree-(4,4) monomials psi^I psibar^J (I, J multisets of size 4
  of the 25 coordinates i = 5k + x, k = row = first ququint, x = second ququint);
  M4[I,J]          = L(psi^I psibar^J)                   >= 0   (moment matrix of Y)
  M22[(a,b),(a',b')] = L(psi^{a+b'} psibar^{b+a'})       >= 0   (|a|=|b|=2; this is Y^Gamma)
  L(|psi|^8) = 1,   minimise L(V_h).
Symmetry reduction (twirling, valid since objective and cones are invariant; checked numerically below):
  diagonal group: row phases U(1)^5, omega^{b x}, omega^{c x^2}, omega^{c k x}  -> block characters
  permutation group G (order 2000): (k,x) -> (c k + e, s x + b k + a)
  complex conjugation -> L real and L(I,J) = L(J,I).
Writes analysis/team_analytic_r8_sdpdata.npz.  Floating point / combinatorial only."""
import os, itertools, time, sys
os.environ.setdefault("OMP_NUM_THREADS", "4")
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from engine.core import char

t0 = time.time()
T = 1 / 26
P5 = 5 ** 4  # unused
K = np.arange(25) // 5
X = np.arange(25) % 5
w = np.exp(2j * np.pi / 5)

# ---------- group ----------
G = []
for c in range(1, 5):
    for s in range(1, 5):
        for b in range(5):
            for e in range(5):
                for a in range(5):
                    G.append(((c * K + e) % 5) * 5 + (s * X + b * K + a) % 5)
G = np.array(G)
print("group order", len(G))


def Vdirect(psi):
    psi = psi / np.linalg.norm(psi)
    q = np.abs(char(psi)) ** 2
    mask = np.zeros((25, 25), bool)
    mask[:5, :] = True  # u1 = 0  <=> u index < 5
    mask[0, 0] = False
    return ((q[mask] - T) ** 2).sum()


rng = np.random.default_rng(1)
psi = rng.normal(size=25) + 1j * rng.normal(size=25)
v0 = Vdirect(psi)
dev = 0.0
for g in G[rng.choice(len(G), 50, replace=False)]:
    p2 = np.zeros(25, complex); p2[g] = psi; dev = max(dev, abs(Vdirect(p2) - v0))
for ph in [w ** (X), w ** (X * X), w ** (K * X), np.exp(1j * rng.normal(size=5))[K]]:
    dev = max(dev, abs(Vdirect(ph * psi) - v0))
dev = max(dev, abs(Vdirect(psi.conj()) - v0))
print("symmetry check: max |V(g psi) - V(psi)| =", dev, " V(psi) =", v0)
assert dev < 1e-12

# ---------- characters ----------
def chi_arr(A):  # A: (n,m) indices -> (n,8) characters
    m = np.stack([(K[A] == k).sum(1) for k in range(5)], 1)
    return np.concatenate([m, (X[A].sum(1) % 5)[:, None], ((X[A] ** 2).sum(1) % 5)[:, None],
                           ((K[A] * X[A]).sum(1) % 5)[:, None]], 1)

B = 390625
def enc4(A):  # sorted (n,4)
    return ((A[:, 0] * 25 + A[:, 1]) * 25 + A[:, 2]) * 25 + A[:, 3]

M4 = np.array(list(itertools.combinations_with_replacement(range(25), 4)))
ch4 = chi_arr(M4)
_, blk4, cnt4 = np.unique(ch4, axis=0, return_inverse=True, return_counts=True)
blk4 = blk4.ravel()
nb4 = blk4.max() + 1
print("Y blocks", nb4, "max", cnt4.max())

# all raw variables (I,J) with equal characters
order = np.argsort(blk4, kind="stable")
starts = np.searchsorted(blk4[order], np.arange(nb4 + 1))
Ilist, Jlist = [], []
for bI in range(nb4):
    rows = order[starts[bI]:starts[bI + 1]]
    ii, jj = np.meshgrid(rows, rows, indexing="ij")
    Ilist.append(ii.ravel()); Jlist.append(jj.ravel())
RI = np.concatenate(Ilist); RJ = np.concatenate(Jlist)
code4 = enc4(M4)
rawcode = code4[RI].astype(np.int64) * B + code4[RJ]
print("raw ordered variables", len(rawcode))

# canonicalise under G and conjugation (swap)
best = np.full(len(rawcode), np.iinfo(np.int64).max)
AI = M4[RI]; AJ = M4[RJ]
for g in G:
    gi = np.sort(g[AI], 1); gj = np.sort(g[AJ], 1)
    ci = enc4(gi).astype(np.int64); cj = enc4(gj).astype(np.int64)
    best = np.minimum(best, np.minimum(ci * B + cj, cj * B + ci))
canon, varid = np.unique(best, return_inverse=True)
varid = varid.ravel()
nv = len(canon)
print("canonical real variables", nv, " t=%.1fs" % (time.time() - t0))
srt = np.argsort(rawcode); rawsorted = rawcode[srt]; varsorted = varid[srt]


def lookup(codes):
    pos = np.searchsorted(rawsorted, codes)
    pos = np.minimum(pos, len(rawsorted) - 1)
    ok = rawsorted[pos] == codes
    return np.where(ok, varsorted[pos], -1)


# ---------- block orbits ----------
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
def block_reps(rowsets_first, rowmap_block, nb, act, ngen):
    """orbits of blocks under generators act(gi, rows) (connected components); min label per orbit"""
    src, dst = [], []
    for gi in range(ngen):
        src.append(np.arange(nb)); dst.append(rowmap_block[act(gi, rowsets_first)])
    src = np.concatenate(src); dst = np.concatenate(dst)
    _, lab = connected_components(coo_matrix((np.ones(len(src)), (src, dst)), shape=(nb, nb)), directed=False)
    mn = np.full(lab.max() + 1, nb); np.minimum.at(mn, lab, np.arange(nb))
    return mn[lab]


idx4 = {c: i for i, c in enumerate(code4)}
code4_to_row = np.full(B, -1); code4_to_row[code4] = np.arange(len(M4))
first4 = order[starts[:-1]]
def act4(gi, rows):
    return code4_to_row[enc4(np.sort(G[gi][M4[rows]], 1))]
roots4 = block_reps(first4, blk4, nb4, act4, len(G))
reps4 = np.unique(roots4)
print("Y block orbits", len(reps4), " t=%.1fs" % (time.time() - t0))

# PPT rows
M2 = np.array(list(itertools.combinations_with_replacement(range(25), 2)))
code2 = M2[:, 0] * 25 + M2[:, 1]
code2_to_row = np.full(625, -1); code2_to_row[code2] = np.arange(len(M2))
pa, pb = np.meshgrid(np.arange(len(M2)), np.arange(len(M2)), indexing="ij")
pa = pa.ravel(); pb = pb.ravel()
ca = chi_arr(M2[pa]); cb = chi_arr(M2[pb])
dch = np.concatenate([ca[:, :5] - cb[:, :5], (ca[:, 5:] - cb[:, 5:]) % 5], 1)
_, blk22, cnt22 = np.unique(dch, axis=0, return_inverse=True, return_counts=True)
blk22 = blk22.ravel(); nb22 = blk22.max() + 1
print("PPT rows", len(pa), "blocks", nb22, "max", cnt22.max())
order22 = np.argsort(blk22, kind="stable")
st22 = np.searchsorted(blk22[order22], np.arange(nb22 + 1))
first22 = order22[st22[:-1]]
n2 = len(M2)
def act22(gi, rows):
    if gi == len(G):  # conjugation swap
        return pb[rows] * n2 + pa[rows]
    g = G[gi]
    ra = code2_to_row[(lambda A: A[:, 0] * 25 + A[:, 1])(np.sort(g[M2[pa[rows]]], 1))]
    rb = code2_to_row[(lambda A: A[:, 0] * 25 + A[:, 1])(np.sort(g[M2[pb[rows]]], 1))]
    return ra * n2 + rb
# include swap as extra generator
roots22 = block_reps(first22, blk22, nb22, act22, len(G) + 1)
reps22 = np.unique(roots22)
print("PPT block orbits", len(reps22), " t=%.1fs" % (time.time() - t0))

# ---------- assemble rep blocks as variable-index matrices ----------
blocks = []  # list of (kind, size, flat var index array)
for b in reps4:
    rows = order[starts[b]:starts[b + 1]]
    ii, jj = np.meshgrid(rows, rows, indexing="ij")
    vi = lookup(code4[ii.ravel()].astype(np.int64) * B + code4[jj.ravel()])
    assert (vi >= 0).all()
    blocks.append(("Y", len(rows), vi))
for b in reps22:
    rows = order22[st22[b]:st22[b + 1]]
    ii, jj = np.meshgrid(rows, rows, indexing="ij")
    ii = ii.ravel(); jj = jj.ravel()
    I = np.sort(np.concatenate([M2[pa[ii]], M2[pb[jj]]], 1), 1)  # a + b'
    J = np.sort(np.concatenate([M2[pb[ii]], M2[pa[jj]]], 1), 1)  # b + a'
    vi = lookup(enc4(I).astype(np.int64) * B + enc4(J))
    assert (vi >= 0).all(), "PPT entry outside character-balanced set"
    blocks.append(("G", len(rows), vi))
sizes = np.array([b[1] for b in blocks])
print("rep blocks:", len(blocks), " sizes Y max", max(b[1] for b in blocks if b[0] == "Y"),
      " PPT sizes hist", np.unique([b[1] for b in blocks if b[0] == "G"], return_counts=True))

# ---------- objective and normalisation ----------
def accumulate(Ipsi, Jbar, coef, out):
    I = np.sort(Ipsi, 1); J = np.sort(Jbar, 1)
    vi = lookup(enc4(I).astype(np.int64) * B + enc4(J))
    ok = vi >= 0
    np.add.at(out, vi[ok], coef[ok])
    return (~ok).sum()

def pt(k, y): return (k % 5) * 5 + (y % 5)
# F4 = 25 sum_{u2} sum_{x1+x2=x3+x4} psi(x1)psi(x2)psi(x3+u)psi(x4+u) psibar(x1+u)psibar(x2+u)psibar(x3)psibar(x4)
x1, x2, x3, u2 = [a.ravel() for a in np.meshgrid(np.arange(25), np.arange(25), np.arange(25), np.arange(5), indexing="ij")]
k1, y1 = x1 // 5, x1 % 5; k2, y2 = x2 // 5, x2 % 5; k3, y3 = x3 // 5, x3 % 5
k4 = (k1 + k2 - k3) % 5; y4 = (y1 + y2 - y3) % 5
Ip = np.stack([pt(k1, y1), pt(k2, y2), pt(k3, y3 + u2), pt(k4, y4 + u2)], 1)
Jb = np.stack([pt(k1, y1 + u2), pt(k2, y2 + u2), pt(k3, y3), pt(k4, y4)], 1)
F4 = np.zeros(nv); nd = accumulate(Ip, Jb, np.full(len(Ip), 25.0), F4)
print("F4 terms", len(Ip), "dropped (unbalanced)", nd)
# N^4
q = np.array(np.meshgrid(*[np.arange(25)] * 4, indexing="ij")).reshape(4, -1).T
N4 = np.zeros(nv); accumulate(q, q, np.ones(len(q)), N4)
# N^2 F2, F2 = 25 sum_{u2} sum_x |psi(x)|^2 |psi(x+u)|^2
i, j, x, u2 = [a.ravel() for a in np.meshgrid(np.arange(25), np.arange(25), np.arange(25), np.arange(5), indexing="ij")]
xu = pt(x // 5, x % 5 + u2)
Q = np.stack([i, j, x, xu], 1)
N2F2 = np.zeros(nv); accumulate(Q, Q, np.full(len(Q), 25.0), N2F2)
obj = F4 - N4 - 2 * T * (N2F2 - N4) + 124 * T * T * N4

# check the polynomial against direct V on a few random states via product-state moments
def moments_of(psi):
    psi = psi / np.linalg.norm(psi)
    c = canon
    I = np.stack([(c // B) // 25 ** (3 - r) % 25 for r in range(4)], 1)
    J = np.stack([(c % B) // 25 ** (3 - r) % 25 for r in range(4)], 1)
    # twirled moment: average over group of psi -> need invariant; instead evaluate on raw and average
    return None

def L_of_state(psi):
    """twirled real moment functional of the pure state psi (average of raw moments over each class)."""
    psi = psi / np.linalg.norm(psi)
    vals = np.prod(psi[AI], 1) * np.prod(psi[AJ].conj(), 1)
    s = np.bincount(varid, weights=vals.real, minlength=nv)
    n = np.bincount(varid, minlength=nv)
    return s / n

for trial in range(3):
    psi = rng.normal(size=25) + 1j * rng.normal(size=25)
    # objective must be computed with the full twirl; class-average of raw moments of a
    # single state is NOT the twirl in general, so compare against the group average of V,
    # which equals V by invariance only when weights per class are uniform.  Use exact twirl:
    Lt = np.zeros(nv)
    for g in G[::1]:
        p2 = np.zeros(25, complex); p2[g] = psi / np.linalg.norm(psi)
        for ph in [1]:
            Lt += L_of_state(p2)
    Lt /= len(G)
    print("check: L(N^4) =", Lt @ N4, " L(V) =", Lt @ obj, " direct V =", Vdirect(psi))

# ---------- Haar moment ----------
from math import factorial
I = np.stack([(canon // B) // 25 ** (3 - r) % 25 for r in range(4)], 1)
J = np.stack([(canon % B) // 25 ** (3 - r) % 25 for r in range(4)], 1)
haar = np.zeros(nv)
same = (I == J).all(1)
for vv in np.where(same)[0]:
    _, cts = np.unique(I[vv], return_counts=True)
    haar[vv] = np.prod([factorial(c) for c in cts]) / (25 * 26 * 27 * 28)
print("Haar: L(N^4) =", haar @ N4, " L(V) = E_Haar[V] =", haar @ obj)
mine = min(np.linalg.eigvalsh(haar[vi].reshape(n, n)).min() for (_, n, vi) in blocks)
print("Haar: min eigenvalue over all rep blocks (Y and PPT) =", mine)

np.savez_compressed(os.path.join(os.path.dirname(__file__), "team_analytic_r8_sdpdata.npz"),
                    canon=canon, obj=obj, N4=N4, haar=haar,
                    kinds=np.array([b[0] for b in blocks]), sizes=sizes,
                    vidx=np.concatenate([b[2] for b in blocks]))
print("saved; total time %.1fs" % (time.time() - t0))

