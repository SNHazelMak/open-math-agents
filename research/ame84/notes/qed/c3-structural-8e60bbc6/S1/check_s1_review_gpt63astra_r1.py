"""Independent numerical falsification tests for S1 (proof_gpt63astra_r1.md).

Numerical checks (floating point) of:
  (R) the rotation rule: rewiring vertex v by pi^{-r}, toggling exponents by e_r(s),
      multiplies a random closed diagram by (-i)^r (ket) or i^r (bra) when psi in V;
  (S) the sewing/splice rule: for a tensor psi with rho_B = 4^{-|B|} I_B exactly
      (built from an isometry on the A|B split), contracting identity wires on A
      between a ket and a bra equals 4^{k-8} times the spliced diagram, with extra
      (possibly twisted, possibly internal) wires between the pair, loops included;
  plus T^4 = D^{(x)8}, T^8 = I, and dim V = 8192.
Convention: content at site t moves to PI[t]; D then acts at destinations 0 and 1
(same as notes/aletheia/84ec098c-.../sector_ops.py and 36426e0b review checks).
"""
import numpy as np
import string

rng = np.random.default_rng(20261221)
PI = [4, 3, 6, 7, 2, 1, 0, 5]          # (0 4 2 6)(1 3 7 5): t -> PI[t]
PIinv = [PI.index(s) for s in range(8)]
Dv = np.array([1., 1., -1., -1.])
MU = -1j


def apply_D(psi, site):
    sh = [1] * 8; sh[site] = 4
    return psi * Dv.reshape(sh)


def apply_T(psi):
    # new axis PI[t] holds old axis t
    out = np.moveaxis(psi, list(range(8)), PI)
    return apply_D(apply_D(out, 0), 1)


def pipow(s, r):
    for _ in range(r % 4):
        s = PI[s]
    return s


def e_r(s, r):
    return sum(1 for j in range(r) if s in (pipow(0, j), pipow(1, j))) % 2


# ---------- T structure ----------
x = rng.normal(size=(4,) * 8) + 1j * rng.normal(size=(4,) * 8)
t = x
for _ in range(4):
    t = apply_T(t)
Dall = x.copy()
for s in range(8):
    Dall = apply_D(Dall, s)
print("T^4 = D^(x)8:", np.allclose(t, Dall))
for _ in range(4):
    t = apply_T(t)
print("T^8 = I:", np.allclose(t, x))
# formula (2) check: T^r = prod Z_{pi^j H} P^r  ->  (T^r psi)_x = psi_z with
# x_s = z_{pi^{-r}(s)}, times prod D^{e_r(s)}
for r in range(8):
    t = x
    for _ in range(r):
        t = apply_T(t)
    u = np.moveaxis(x, list(range(8)), [pipow(s, r) for s in range(8)])
    for s in range(8):
        if e_r(s, r):
            u = apply_D(u, s)
    assert np.allclose(t, u), r
print("formula (2) for r=0..7: True")
# dim V via trace of projector: tr T^r = 0 unless pi^r = id (r=0,4); tr T^4 = tr(D)^8 = 0
print("dim V = 4^8/8 =", 4 ** 8 // 8)


def proj_V(v):
    acc = np.zeros_like(v); t = v
    for r in range(8):
        acc += MU ** (-r) * t
        t = apply_T(t)
    return acc / 8


psi = proj_V(x); psi /= np.linalg.norm(psi)
print("T psi = -i psi:", np.allclose(apply_T(psi), MU * psi))


# ---------- diagram evaluator ----------
# vertices: list of (kind, tensor); edges: list of (ket_v, ket_port, bra_v, bra_port, exp)
def evaluate(verts, edges, loops=()):
    # D^a is diagonal, so (D^a)_{y,x} = delta_{xy} D_x^a: absorb it at the ket port.
    letters = iter(string.ascii_letters)
    subs = [[None] * 8 for _ in verts]
    tens = [ten if kind == 'ket' else ten.conj() for kind, ten in verts]
    for (kv, kp, bv, bp, a) in edges:
        l = next(letters)
        subs[kv][kp] = l; subs[bv][bp] = l
        if a:
            tens[kv] = apply_D(tens[kv], kp)
    specs = [''.join(sb) for sb in subs]
    val = np.einsum(','.join(specs) + '->', *tens, optimize='optimal') if verts else 1.0
    for a in loops:
        val *= 4.0 if a % 2 == 0 else 0.0
    return val


def random_diagram(kets, bras, nk):
    # each ket sends 4 random ports to each bra (keeps contraction cost moderate)
    edges = []
    bports = {b: list(rng.permutation(8)) for b in bras}
    for kv in kets:
        kp = list(rng.permutation(8))
        for j, bv in enumerate(bras):
            for p in kp[4 * j:4 * j + 4]:
                edges.append((kv, int(p), bv, int(bports[bv].pop()), int(rng.integers(2))))
    return edges


def rotate(edges, v, r):
    new = []
    inv = lambda s: pipow(s, (4 - r % 4) % 4)
    for (kv, kp, bv, bp, a) in edges:
        if kv == v:
            a = (a + e_r(kp, r)) % 2; kp = inv(kp)
        if bv == v:
            a = (a + e_r(bp, r)) % 2; bp = inv(bp)
        new.append((kv, kp, bv, bp, a))
    return new


# (R) rotation tests: 2 kets (0,1), 2 bras (2,3)
verts = [('ket', psi), ('ket', psi), ('bra', psi), ('bra', psi)]
worst = 0.0
for trial in range(12):
    E = random_diagram([0, 1], [2, 3], 16)
    F0 = evaluate(verts, E)
    for v in range(4):
        for r in range(8):
            F1 = evaluate(verts, rotate(E, v, r))
            chi = MU if verts[v][0] == 'ket' else np.conj(MU)
            worst = max(worst, abs(F1 - chi ** r * F0) / max(abs(F0), 1e-300))
    if trial == 0:
        print("sample |F(G)| =", abs(F0))
print("rotation rule max rel. error over 12 diagrams x 4 vertices x 8 r:", worst)
# negative control: using the wrong phase for a bra
E = random_diagram([0, 1], [2, 3], 16); F0 = evaluate(verts, E)
F1 = evaluate(verts, rotate(E, 2, 1))
print("control: bra r=1 ratio =", np.round(F1 / F0, 10), "(expect +i, not -i)")


# (S) sewing tests
def flat_tensor(A):
    B = [s for s in range(8) if s not in A]
    k = len(A)
    M = rng.normal(size=(4 ** k, 4 ** (8 - k))) + 1j * rng.normal(size=(4 ** k, 4 ** (8 - k)))
    Q, _ = np.linalg.qr(M)                       # reduced QR: orthonormal columns
    Vis = Q / 2 ** (8 - k)                       # sum_a |V_ab|^2 = 4^{-|B|}
    ten = Vis.reshape((4,) * 8)
    return np.moveaxis(ten, list(range(8)), A + B)


def splice(verts, edges, K, Bv, A):
    """Delete ket K and bra Bv (matched by identity wires on A), splice via deltas on B."""
    B = [s for s in range(8) if s not in A]
    out_of_K = {e[1]: e for e in edges if e[0] == K}     # K port -> edge
    into_Bv = {e[3]: e for e in edges if e[2] == Bv}     # Bv port -> edge
    for s in A:
        e = out_of_K[s]; assert e[2] == Bv and e[3] == s and e[4] == 0
    new, loops, used = [], [], set()
    for e in edges:
        if e[0] == K or e[2] == Bv:
            continue
        new.append(e)
    # paths starting at an external ket port and entering Bv
    for s in B:
        e = into_Bv[s]
        if e[0] == K:
            continue
        src, a, port = (e[0], e[1]), e[4], s
        while True:
            used.add(port)
            f = out_of_K[port]
            a += f[4]
            if f[2] == Bv:
                port = f[3]
                continue
            new.append((src[0], src[1], f[2], f[3], a % 2)); break
    # remaining B ports form closed loops inside the pair
    for s in B:
        if s in used:
            continue
        a, port = 0, s
        while port not in used:
            used.add(port)
            f = out_of_K[port]
            assert f[2] == Bv
            a += f[4]; port = f[3]
        loops.append(a % 2)
    # relabel remaining vertices
    keep = [i for i in range(len(verts)) if i not in (K, Bv)]
    idx = {o: n for n, o in enumerate(keep)}
    new = [(idx[a], b, idx[c], d, x) for (a, b, c, d, x) in new]
    return [verts[i] for i in keep], new, loops


worst = 0.0; nloops = 0; zmax = 0.0; nzero = 0
for k in (4, 5, 6, 7, 8):
    for trial in range(6):
        A = sorted(rng.choice(8, size=k, replace=False).tolist())
        B = [s for s in range(8) if s not in A]
        phi = flat_tensor(A)
        mat = np.moveaxis(phi, A + B, list(range(8))).reshape(4 ** k, 4 ** (8 - k))
        assert np.allclose(mat.T @ mat.conj(), np.eye(4 ** (8 - k)) / 4 ** (8 - k))
        other = rng.normal(size=(4,) * 8) + 1j * rng.normal(size=(4,) * 8)
        other2 = rng.normal(size=(4,) * 8) + 1j * rng.normal(size=(4,) * 8)
        # vertices: 0 ket phi, 1 bra phi, 2 ket other, 3 bra other2
        verts = [('ket', phi), ('bra', phi), ('ket', other), ('bra', other2)]
        edges = [(0, s, 1, s, 0) for s in A]
        # B ports of K(0) and Bv(1): mix internal and external wiring
        kfree = [(0, s) for s in B] + [(2, p) for p in range(8)]
        bfree = [(1, s) for s in B] + [(3, p) for p in range(8)]
        # bias: make some internal K->Bv wires, including permutations of B
        perm = rng.permutation(len(bfree))
        if trial % 2 == 0 and len(B) >= 2:   # force an internal cycle on B
            sub = rng.permutation(len(B))
            ext = rng.permutation(np.arange(len(B), len(bfree)))
            perm = np.concatenate([sub, ext])
        for i, (kv, kp) in enumerate(kfree):
            bv, bp = bfree[perm[i]]
            edges.append((kv, kp, bv, bp, int(rng.integers(2))))
        F = evaluate(verts, edges)
        v2, e2, loops = splice(verts, edges, 0, 1, A)
        nloops += len(loops)
        G = 4.0 ** (k - 8) * evaluate(v2, e2, loops)
        if G == 0:   # a D-loop forced the spliced value to 0 exactly
            zmax = max(zmax, abs(F)); nzero += 1
        else:
            worst = max(worst, abs(F - G) / abs(G))
print("sewing rule, k=4..8, 30 diagrams, %d internal loops:" % nloops)
print("  max rel. error where spliced value != 0:", worst)
print("  %d cases with an odd (D) loop, spliced value 0; max |F(G)| there:" % nzero, zmax)

