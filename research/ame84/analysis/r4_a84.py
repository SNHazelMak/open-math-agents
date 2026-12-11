"""STRUCTURE round 4, (8,4) part.
(A) r4s2 F4 graph states with 34/35 perfect cuts (edges from traj 'graph_end' records). Map to a 16-qubit graph state
    (F4 = F2^2 via trace form), enumerate ALL Paulis of site-weight <= 4 (sum_w C(8,w) 15^w = 3.74e6, done per support as
    16^|T| XOR tables -> ~5e6 uint16 ops) and record the minimum site-weight of each of the 2^16 stabilizer cosets (syndromes).
    Weight-<=4 elements of S (syndrome 0) are the only nonzero Weyl moments; 'deep' cosets (min weight >= 5) are what an
    orthogonal shift-superposition ansatz psi = sum_j c_j E_j|G> would need (pairwise syndrome differences deep).
(B) r4s2 final states s0/s1: cut errors, Shor-Laflamme A_j (sum over all j-subsets, A_0 = 1) via purities, per-4-set A4(T),
    LU overlaps with the graph seed and with the r3s2 0.624 parent.  Cost: weight_enumerator 256 purities on <=256x256 (~2 s),
    lu_overlap 8 sites x 65536 (~10 s each)."""
import itertools, json, sys, time
import numpy as np
sys.path.insert(0, '.'); sys.path.insert(0, 'analysis'); sys.path.insert(0, 'strategies')
from engine.core import Problem
from lib import lu_overlap
import r4s2

P = Problem(8, 4)
RUN = 'runs/20261209-230439_r4s2'


def graph_records():
    out = []
    for s in (0, 1):
        for line in open(f'{RUN}/traj_n8_d4_s{s}.jsonl'):
            r = json.loads(line)
            if r.get('phase') == 'graph_end' and r.get('kind') == 'field':
                out.append((s, r))
    return out


def qubit_adjacency(G, edges):
    F = G.fields[0]
    mul, add = np.asarray(F.mul_t), np.asarray(F.add_t)
    tr = np.zeros(4, dtype=int); xp = np.arange(4)
    for _ in range(F.k):
        tr = add[tr, xp]; prev = xp
        for _ in range(F.p - 1):
            xp = mul[xp, prev]
    basis = [1, 2]  # F2-basis of F4 (check: add[1,2] != 0)
    assert add[1, 2] not in (0, 1, 2)
    A = np.zeros((16, 16), dtype=np.uint8)
    for a, b, w in zip(G.a, G.b, edges):
        if w:
            for i in range(2):
                for j in range(2):
                    A[2 * a + i, 2 * b + j] = A[2 * b + j, 2 * a + i] = tr[mul[w, mul[basis[i], basis[j]]]] & 1
    return A


def coset_min_weights(A):
    # Pauli X^a Z^b has syndrome b + A a. Per site 16 local patterns (a1,a2,b1,b2).
    syn_site = np.zeros((8, 16), dtype=np.int64)
    for i in range(8):
        for p in range(16):
            a = np.zeros(16, np.uint8); b = np.zeros(16, np.uint8)
            a[2 * i], a[2 * i + 1], b[2 * i], b[2 * i + 1] = p & 1, (p >> 1) & 1, (p >> 2) & 1, (p >> 3) & 1
            s = (b + A @ a) % 2
            syn_site[i, p] = int((s.astype(np.int64) << np.arange(16)).sum())
    minw = np.full(1 << 16, 99, dtype=np.int64)
    count = np.zeros((5, 1 << 16), dtype=np.int64)  # number of Paulis of exact weight w in each coset
    for w in range(5):
        for T in itertools.combinations(range(8), w):
            acc = np.zeros(1, dtype=np.int64)
            for i in T:
                acc = (acc[:, None] ^ syn_site[i, 1:][None, :]).ravel()
            np.add.at(count[w], acc, 1)
    for w in range(4, -1, -1):
        minw[count[w] > 0] = w
    return minw, count


def per_set_A(psi):
    d = 4; n = 8
    B = {}
    for k in range(n + 1):
        for S in itertools.combinations(range(n), k):
            Sc = [j for j in range(n) if j not in S]
            M = psi.transpose(list(S) + Sc).reshape(d ** k, -1)
            R = M @ M.conj().T if k <= n - k else M.conj().T @ M
            B[S] = d ** k * np.vdot(R, R).real
    Aset = {}
    for T in B:
        Aset[T] = sum((-1) ** (len(T) - k) * B[S] for k in range(len(T) + 1) for S in itertools.combinations(T, k))
    Aj = np.zeros(n + 1)
    for T, v in Aset.items():
        Aj[len(T)] += v
    return Aj, Aset


def main():
    t0 = time.time()
    G = r4s2._Graph(P, 'field', 4)
    graphs = {}
    for s, r in graph_records():
        edges = np.array(r['graph_edges'], dtype=np.uint8)
        z = G.state(edges)
        e = P.cut_errors(z)
        bad = [i for i in range(35) if e[i] > 1e-9]
        print(f'graph s{s}: perfect {35 - len(bad)}/35, bad cuts {[(P.cuts[i][0], round(e[i], 4)) for i in bad]}')
        A = qubit_adjacency(G, edges)
        minw, count = coset_min_weights(A)
        hist = np.bincount(minw, minlength=6)[:6]
        print(f'  coset min site-weight histogram (w=0..5+): {hist.tolist()}  deep(>=5): {(minw >= 5).sum()}  covering radius {minw.max()}')
        print(f'  weight-1..4 stabilizer elements (syndrome 0): {[int(count[w][0]) for w in range(1, 5)]}')
        print(f'  Paulis of weight 1..4 per coset: min {count[1:].sum(0).min()} max {count[1:].sum(0).max()} (time {time.time() - t0:.1f}s)')
        Aj, Aset = per_set_A(z)
        print('  A_j:', np.round(Aj, 3).tolist())
        print('  4-sets with A4(T) > 0:', [(T, round(v, 3)) for T, v in Aset.items() if len(T) == 4 and v > 1e-9])
        graphs[s] = z
    parent = np.load('runs/20261209-220306_r3s2/state_n8_d4_s1.npy'); parent /= np.linalg.norm(parent)
    rng = np.random.default_rng(5)
    for s in (0, 1):
        psi = np.load(f'{RUN}/state_n8_d4_s{s}.npy'); psi = psi / np.linalg.norm(psi)
        e = P.cut_errors(psi)
        o = np.argsort(e)[::-1]
        print(f'\nr4s2 s{s}: max_err {e.max():.5f} mean {e.mean():.5f} min {e.min():.5f} CV {e.std() / e.mean():.3f}')
        print('  worst 5 cuts:', [(P.cuts[i][0], round(e[i], 4)) for i in o[:5]], ' best 3:', [(P.cuts[i][0], round(e[i], 4)) for i in o[-3:]])
        print('  err histogram (0.1 bins):', np.histogram(e, bins=np.arange(0, 1.01, 0.1))[0].tolist())
        Aj, Aset = per_set_A(psi)
        a4 = np.array([v for T, v in Aset.items() if len(T) == 4])
        a3 = np.array([v for T, v in Aset.items() if len(T) == 3])
        print('  A_j:', np.round(Aj, 4).tolist())
        print(f'  A4(T): min {a4.min():.4f} max {a4.max():.4f} CV {a4.std() / a4.mean():.3f};  A3(T) max {a3.max():.5f}')
        site = [sum(v for T, v in Aset.items() if len(T) == 4 and i in T) for i in range(8)]
        print('  per-site A4 load:', np.round(site, 3).tolist())
        # complementary-pair structure: A4(T) vs A4(T^c)
        pairs = [(Aset[T], Aset[tuple(j for j in range(8) if j not in T)]) for T in Aset if len(T) == 4 and 0 in T]
        pr = np.array(pairs)
        print(f'  corr(A4(T), A4(T^c)) = {np.corrcoef(pr[:, 0], pr[:, 1])[0, 1]:.3f}')
        t = time.time()
        for name, ref in [('graph s0', graphs.get(0)), ('graph s1', graphs.get(1)), ('r3s2 s1 parent', parent)]:
            if ref is not None:
                print(f'  LU overlap with {name}: {lu_overlap(psi, ref, rng, restarts=2, iters=150):.4f}')
        print(f'  ({time.time() - t:.1f}s)', flush=True)
    print(f'total {time.time() - t0:.1f}s')


if __name__ == '__main__':
    main()
