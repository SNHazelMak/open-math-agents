"""Replay the non-Fourier leaves, validate circle cores by independent Smith/Hermite tests."""
from collections import Counter
import gzip
import hashlib
import json

from pysat.solvers import Solver
from sympy import Matrix, ZZ, eye
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_decomp

from check_census import CENSUS, EXACT, HERE, rows
from check_fourier import physical, planes
from native_runtime import load

CHOICES = {81134483020293: list(range(20)),
           81188303121625: [0, 16, 19, 21, 22, 23, 24, 27],
           81189031227575: [4, 17, 21, 26, 27]}
LAST = 85848042902006


def independent_equations(eqs, M):
    source = list(eqs)
    F = Matrix([f for f, _, _ in source])
    R = Matrix([list(r) for _, r, _ in source])
    D, U, V = smith_normal_decomp(F, domain=ZZ)
    assert U*F*V == D and abs(U.det()) == abs(V.det()) == 1
    L = U[D.rank():, :]
    assert L*F == Matrix.zeros(L.rows, F.cols) and L.rows
    A = L*R[:, :-1]
    b = L*R[:, -1]
    H = hermite_normal_form(A.row_join(M*eye(A.rows)))
    assert any(v.q != 1 for v in H.inv()*b)


def main():
    sol = load()
    geo = sol.r.Geo(2, 6, 2)
    ws = {w["key"]: w["cert"] for w in map(json.loads, (CENSUS / "spectral_witnesses.jsonl").read_text().splitlines())}
    out = {}
    rare = [r for r in rows() if not ws[r["key"]]]
    assert len(rare) == 47
    orig = sol.characters.eliminate
    calls = []

    def both(eqs, nr, nf):
        data = list(eqs)
        independent_equations(data, sol.characters.M)
        calls.append(len(data))
        return orig(iter(data), nr, nf)
    sol.characters.eliminate = both
    for row in rare:
        key = row["key"]
        geom = sol.geometry(geo, row)
        assert geom == planes(physical(row["conf"]), 8)
        a = sol.backbone.solve_row(geo, row, True)
        if isinstance(a, dict):
            assert a["reason"] == "root_sat"
            out[key] = "root_sat"
            continue
        rel = sol.global_phase.fixed(a)
        if not sol.global_phase.check(rel)[0]:
            out[key] = "global_lattice"
            continue
        if key == LAST:
            out[key] = "separate_shadow_check"
            continue
        if key not in CHOICES:
            e = sol.local_phase.rowcheck(geo, row)
            assert e["reason"] == "no_block_template"
            out[key] = e["reason"]
            continue
        fn = EXACT / f"certificate_{key}.json"
        count = json.loads(fn.read_text())["blocks"]

        def check_formula(cnf, axes, cores, locations):
            # Compare exactly to the exported material; independent Boolean
            # proofs of these bytes are checked by check_rup.py.
            groups = [tuple(v for v, _ in g) for g in axes]
            assert len(set(groups)) == len(groups)
            wanted = set(groups)
            base = [c for c in cnf if tuple(c) not in wanted]
            assert len(base) + len(groups) == len(cnf)
            base.extend([[-w for w in c] for c in cores])
            keep = CHOICES[key]
            small = base + [groups[i] for i in keep]
            n = max(abs(v) for c in cnf for v in c)
            payload = (f"p cnf {n} {len(small)}\n" +
                       "".join(" ".join(map(str, c))+" 0\n" for c in small)).encode()
            assert payload == gzip.decompress((EXACT / f"s3_{key}.cnf.gz").read_bytes())
            with Solver(name="minisat22", bootstrap_with=base) as s:
                for i in keep:
                    s.add_clause([-(n+1+i), *groups[i]])
                for omit in keep:
                    assert s.solve(assumptions=[n+1+i for i in keep if i != omit])
            return {"hash": hashlib.sha256(payload).hexdigest()}
        status, e = sol.characters.solve(geom, a, sol.rooted_blocks, count, 0, 2, None, fn, True, check_formula)
        assert status == "certified none"
        print("Rebuilt", key, "root blocks per cut", count, "distinct disjunctions", e["distinct_blocks"],
              "cores", e["replayed_cores"], e["hash"], flush=True)
        out[key] = "circle_template"
    assert len(calls) == 34
    print("Non-Fourier breakdown:", dict(Counter(out.values())), "Smith/Hermite-rejected theory cores:", len(calls))
    (HERE / "rare_methods.json").write_text(json.dumps(out, indent=1, sort_keys=True)+"\n")


if __name__ == "__main__":
    main()
