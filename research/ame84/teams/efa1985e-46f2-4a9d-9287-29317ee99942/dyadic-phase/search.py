"""Exact syndrome-compressed dyadic tests, followed by unconstrained phase descent."""
import os
import sys
import time
import faulthandler
import argparse
import itertools
import json
from pathlib import Path

START = time.monotonic()
HERE = Path(__file__).resolve().parent
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "4"
sys.path.insert(0, str(Path.cwd()))
LOG = (HERE / "progress.jsonl").open("a", buffering=1)
faulthandler.enable(LOG)
sys.stderr = LOG
import numpy as np
from scipy.optimize import minimize
from threadpoolctl import threadpool_limits
from engine.core import Problem

LIMITS = threadpool_limits(4)
P = Problem(8, 4)
RNG = np.random.default_rng(11401)
THRESHOLD = 2*np.sqrt(3)-3-1e-9
WORD = np.arange(65536, dtype=np.uint16)
PARITY = np.array([i.bit_count() & 1 for i in range(65536)], np.uint8)
IDX = np.arange(256)
BEST = np.inf
SUMMARY = {}
RUN = str(time.time_ns())
N = 0


def log(event, **data):
    print(json.dumps(dict(run=RUN, t=round(time.monotonic()-START, 3),
                          event=event, **data)), file=LOG)


def report(cycle):
    with (HERE / "notebook.md").open("a", encoding="utf-8") as book:
        print(f"\n### Run {RUN}, through cycle {cycle} (cumulative)\n", file=book)
        print("Reproduce with the production command above; use this run's "
              "`progress.jsonl` summary for the exact masks and coefficients. "
              "Timing affects proposal counts. Columns are independent minima.\n", file=book)
        print("|Family|Trials|Verified exact bad cuts|Verified exact bad rows|"
              "Verified exact bad pairs|Numerical best engine max_err|\n"
              "|---|---:|---:|---:|---:|---:|", file=book)
        for name, r in SUMMARY.items():
            print(f"|{name}|{r['tests']}|{r.get('cuts','–')}|{r.get('rows','–')}|"
                  f"{r.get('pairs','–')}|{r['max_err']:.15g}|", file=book)


def save(name, state):
    path = HERE / name
    with path.with_suffix(".part").open("wb") as f:
        np.save(f, state)
    os.replace(path.with_suffix(".part"), path)


def direct(labels, q, both=False):
    """Independent uncompressed integer verification, including all row pairs."""
    counts = []
    for a, b in P.cuts:
        for order in ([a+b, b+a] if both else [a+b]):
            h = labels.reshape(P.shape).transpose(order).reshape(256, 256)
            bad = np.zeros(256, bool)
            pairs = 0
            for i in range(255):
                dif = (h[i]-h[i+1:]) % q
                bins = np.bincount((dif+q*IDX[:255-i, None]).ravel(),
                                   minlength=q*(255-i)).reshape(-1, q)
                failures = (bins[:, :q//2] != bins[:, q//2:]).any(1)
                bad[i] |= failures.any()
                bad[i+1:] |= failures
                pairs += int(failures.sum())
            counts.append((int(bad.sum()), pairs))
    return np.array(counts)


def measure(x, family, detail, labels=None, q=None):
    global BEST, N
    N += 1
    x = x.reshape(P.shape)
    x = x / np.linalg.norm(x)
    err = P.metrics(x)["max_err"]
    row = SUMMARY.setdefault(family, dict(tests=0, max_err=1e9))
    row["tests"] += 1
    if err < row["max_err"]:
        row.update(max_err=err, at=detail)
    if err < BEST:
        BEST = err
        save("best_state.npy", x)
        log("record", family=family, err=err, at=detail)
        if err < THRESHOLD:
            save(f"below_incumbent_{RUN}_{N}.npy", x)
    if err < 1e-12:
        worst = 0.
        for a in itertools.combinations(range(8), 4):
            order = a + tuple(i for i in range(8) if i not in a)
            mat = x.transpose(order).reshape(256, 256)*16
            worst = max(worst, float(np.linalg.norm(mat @ mat.conj().T - np.eye(256))/16))
        exact = labels is not None and not direct(labels, q, True).any()
        if worst < 1e-12:
            save("ame_candidate.npy", x)
            hit = dict(family=family, max_err=err, check70=worst, exact=exact, at=detail)
            if exact:
                save("exact_labels.npy", labels.reshape(P.shape))
            (HERE / f"HIT-{RUN}-{N}.json").write_text(json.dumps(hit))
            log("hit", **hit)
            raise SystemExit
    return err


def graph():
    # L3 graph34_output.txt; construct the trace polynomial, not a state file.
    upper = ("3222100", "303232", "23222", "2313", "231", "32", "0")
    mul = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]], np.uint8)
    letters = [(WORD >> (14-2*i)) & 3 for i in range(8)]
    out = np.zeros(65536, np.uint8)
    for i, edges in enumerate(upper):
        for j, g in enumerate(edges, i+1):
            out ^= mul[int(g), mul[letters[i], letters[j]]] >> 1
    return out


G = graph()


class Family:
    def __init__(self, name, masks, terms, q):
        self.name, self.q = f"{name}-{q}", q
        self.masks, self.terms = masks, terms
        self.roots = np.exp(2j*np.pi*np.arange(q)/q)/256
        self.s = sum((PARITY[WORD & m] << i) for i, m in enumerate(masks))
        t = np.arange(1 << len(masks))
        self.basis = np.array([(t & m) == m for m in terms], np.int32)
        self.cuts = []
        for cut in P.cuts:
            h = P.flatten(G.reshape(P.shape), cut)
            z = P.flatten(self.s.reshape(P.shape), cut)
            r, nr = np.unique(z[:, 0], return_counts=True)
            c, rep, inv = np.unique(z[0], return_index=True, return_inverse=True)
            # For a row XOR d, the quadratic graph difference is a column
            # character up to constant sign. Nontrivial on ker(c) => cancels.
            char = h ^ h[0] ^ h[:, :1] ^ h[0, 0]
            good = np.flatnonzero((char == char[:, rep][:, inv]).all(1))[1:]
            if len(good):
                y = r[:, None, None] ^ c[None, None, :]
                shift = y ^ z[good, 0][None, :, None]
                signs = char[good][:, rep].astype(np.int32)*(q//2)
                offsets = q*np.arange(shift.size//len(c), dtype=np.int32)
                self.cuts.append((nr, y, shift, signs, offsets[:, None]))
            else:
                self.cuts.append(None)

    def defects(self, table):
        scores = []
        for data in self.cuts:
            if data is None:
                scores.append((0, 0))
                continue
            nr, y, shift, signs, offsets = data
            k = ((table[y]-table[shift]+signs) & (self.q-1)).reshape(len(offsets), -1)
            hist = np.bincount((k+offsets).ravel(), minlength=len(k)*self.q).reshape(len(k), 2, -1)
            bad = (hist[:, 0] != hist[:, 1]).any(1).reshape(len(nr), -1)
            scores.append((int(nr @ bad.any(1)), int(nr @ bad.sum(1))//2))
        return np.array(scores)

    def evaluate(self, coeff, check=False):
        table = coeff @ self.basis % self.q
        labels = (G*(self.q//2)+table[self.s]) % self.q
        stats = self.defects(table)
        if check:
            assert np.array_equal(stats, direct(labels, self.q))
            log("histogram_crosscheck", family=self.name, passed=True)
        rows, pairs = map(int, stats.sum(0))
        cuts = int(np.count_nonzero(stats[:, 0]))
        detail = dict(rows=rows, pairs=pairs, cuts=cuts, coeff=coeff.tolist(),
                      masks=self.masks, terms=self.terms)
        x = self.roots[labels]
        err = measure(x, self.name, detail, labels, self.q)
        if not cuts:
            raise RuntimeError("Integer zero did not pass numerical verification")
        result = SUMMARY[self.name]
        for field in ("rows", "pairs", "cuts"):
            if detail[field] < result.get(field, 10**9):
                result[field] = detail[field]
                result[field+"_at"] = dict(detail, err=err)
        return (rows, err), x


def make(name, q, first):
    if name == "plane":
        # One bit per site, triples of two parallel AG(3,2) planes plus
        # transverse triples. Vary the affine frame and bit directions.
        order = list(range(8)) if first else RNG.permutation(8).tolist()
        masks = [int(RNG.integers(1, 4)) << (2*i) for i in order]
        terms = [7, 112, 11, 13, 14, 176, 208, 224, 21, 42, 84, 168, 15, 240]
    else:
        # Four XORs, each spanning both sides of the graph's singular cut.
        while True:
            masks = RNG.integers(1, 65536, size=4).tolist()
            s = sum(PARITY[WORD & m] << i for i, m in enumerate(masks))
            z = s.reshape(P.shape).transpose(0,1,3,5,2,4,6,7).reshape(256,256)
            if len(np.unique(z[0])) == len(np.unique(z[:, 0])) == 16:
                break
        terms = [7, 11, 13, 14, 15, 3, 5, 6, 9, 10, 12, 1, 2, 4, 8]
    return Family(name, masks, terms, q)


def discrete(f, end, cycle, smoke):
    q = f.q
    coeff = np.zeros(len(f.terms), np.int32)
    seen = set()
    best = lex = (10**6, np.inf)
    best_err = np.inf
    starts = {}
    def visit(v, check=False):
        nonlocal best, best_err
        score, x = f.evaluate(v, check)
        seen.add(v.tobytes())
        if score < best:
            best = score
            starts["rows"] = (x, v.copy())
        if score[1] < best_err:
            best_err = score[1]
            starts["error"] = (x, v.copy())
        return score
    coeff[:2] = [1, q-1]
    lex = visit(coeff, cycle == 0)
    if cycle == 0 and not smoke:
        for a, b in itertools.product(range(q), repeat=2):
            if time.monotonic() >= end:
                break
            if (a, b) in ((0, 0), (1, q-1)):
                continue
            coeff[:2] = [a, b]
            visit(coeff)
        log("grid", family=f.name, count=len(seen), complete=len(seen)==q*q-1,
            summary=SUMMARY[f.name])
        coeff = starts["rows"][1].copy()
        lex = best
    step = 0
    while time.monotonic() < end:
        if step % 80 == 79:
            coeff = starts["error" if step % 160 == 79 else "rows"][1].copy()
            lex = visit(coeff)
        v = coeff.copy()
        idx = RNG.choice(len(v), size=int(RNG.choice([1,1,1,2,3])), replace=False)
        v[idx] = (v[idx]+RNG.integers(1, q, size=len(idx))) % q
        if v.tobytes() in seen or not v[:5 if len(v)==15 else 14].any():
            continue
        score = visit(v)
        temp = .018**((step % 80)/80)
        delta = (score[0]-lex[0])/500 if score[0]!=lex[0] else (score[1]-lex[1])/.12
        if score < lex or RNG.random() < np.exp(-delta/temp):
            coeff, lex = v, score
        step += 1
        if step % 100 == 0:
            log("anneal", family=f.name, step=step, summary=SUMMARY[f.name])
    log("discrete", family=f.name, cycle=cycle, count=len(seen), summary=SUMMARY[f.name])
    return starts


class Deadline(Exception):
    pass


def relax(f, start, end, cycle, source):
    x, v = start
    angles = np.angle(x) + RNG.normal(0, [.025, .18, .45][cycle % 3], x.size)
    detail = dict(cycle=cycle, source=source, coeff=v.tolist(), masks=f.masks, terms=f.terms)
    family = "continuous-"+f.name
    eye = np.eye(256)
    t0 = time.monotonic()
    step = 0
    def fun(theta):
        nonlocal step
        if time.monotonic() >= end:
            raise Deadline
        psi = (np.exp(1j*theta)/256).reshape(P.shape)
        err = measure(psi, family, dict(detail, step=step, beta=beta))
        step += 1
        if step % 80 == 0:
            log("descent", family=family, step=step, beta=beta, err=err, best=BEST)
        costs, deriv = [], []
        for cut in P.cuts:
            m = P.flatten(psi, cut)
            g = 256*(m @ m.conj().T)-eye
            costs.append(np.vdot(g, g).real/256)
            deriv.append(P.unflatten(4*(g @ m), cut))
        peak = max(costs)
        w = np.exp(beta*(np.asarray(costs)-peak))
        val = peak+np.log(w.sum())/beta
        grad = sum(a*d for a, d in zip(w/w.sum(), deriv))
        return val*65536, ((psi.conj()*grad).imag*65536).ravel()
    try:
        for beta, fraction in ((.15,.22), (3.,.46), (25.,.72), (240.,1.)):
            remaining = max(1, int((t0+(end-t0)*fraction-time.monotonic()) *
                                   max(1, step)/max(.5,time.monotonic()-t0)))
            result = minimize(fun, angles, method="L-BFGS-B", jac=True,
                              options=dict(maxiter=remaining, maxcor=10, ftol=1e-14, gtol=1e-10))
            angles = result.x
    except Deadline:
        pass
    log("relaxed", family=family, steps=step, summary=SUMMARY.get(family))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=float, default=8880)
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    deadline = time.monotonic()+args.seconds
    log("begin", args=vars(args))
    sequence = list(itertools.product((8, 16), ("plane", "parity")))
    cycle = 0
    while time.monotonic() < deadline:
        for i, (q, name) in enumerate(sequence):
            now = time.monotonic()
            if now >= deadline:
                break
            length = (deadline-now)/(4-i) if args.smoke else min(360, deadline-now)
            end = now+length
            f = make(name, q, cycle == 0)
            starts = discrete(f, now+length*(.48 if cycle==0 else .28), cycle, args.smoke)
            for j, source in enumerate(("error", "rows")):
                if time.monotonic() >= end:
                    break
                until = end if j else (end+time.monotonic())/2
                relax(f, starts[source], until, cycle, source)
            log("summary", summary=SUMMARY)
        if not args.smoke:
            report(cycle)
        cycle += 1
        if args.smoke:
            break
    log("end", tests=N, summary=SUMMARY)


if __name__ == "__main__":
    main()
