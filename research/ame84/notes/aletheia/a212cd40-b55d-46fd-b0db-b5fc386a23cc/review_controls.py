"""Independent rank-zero clause census and checker sanity controls."""
import json
import subprocess
from itertools import combinations
from math import comb
from pathlib import Path


HERE = Path(__file__).resolve().parent


def census():
    def atmost(n, b):
        return (n - b) * (2 * b + 1) - b

    def exact(n, b):
        return atmost(n, b) + atmost(n, n - b)

    sites = range(8)
    entries = [(set(s), i) for s in combinations(sites, 4) for i in s][:80]
    lex = 5 * len(entries)
    for j, k in combinations(sites, 2):
        for s, i in entries:
            if i in (j, k) or ((j in s) != (k in s)):
                lex += 1
    proj = sum(comb(8, n) * 4**n for n in (5, 6, 7))
    live = 4**8 - sum(comb(8, n) * 3**n for n in (1, 2, 3))
    families = dict(
        root=1,
        short=4**8-live,
        four=70*(1+atmost(81, 1)),
        diagonal=35*81**2,
        letter=70*4*3*(1+27),
        split=8*comb(7, 2)*3*(1+comb(5, 3)),
        distinct=comb(35, 2)*(1+8*3),
        missing=56*5*3*5,
        cap=56*5*3*comb(4, 3),
        force=56*5*3*2*3**4,
        special=56*5*4,
        unique=56*(1+comb(15, 2)),
        full=56*exact(243, 2),
        seven=8*exact(35, 7),
        lex=lex*6,
        first=8*(35*(2*27+2*(1+27))+2*34),
        projection=proj*(1+4+comb(4, 2)),
        six_lower=comb(8, 6)*4**6*comb(6, 5),
        six_upper=comb(8, 6)*4**6*comb(6, 4),
        balance=70*4*4**4*comb(4, 3)*2,
        delta=35*4*4**4*4,
        square=35*4*3*live,
    )
    variables = (4**8 + 70*80 + 70*4*3 + comb(35, 2)*8 + 56*20
                 + 56*2*2*241 + 8*2*7*28 + lex + 8*35*2 + proj + 35*4*4**4*3)
    expected = json.loads((HERE / '0-00001.json').read_text())
    assert families == expected['families']
    assert sum(families.values()) == expected['clauses']
    assert variables == expected['variables']
    print('Independent rank-zero census:', variables, 'variables;', sum(families.values()), 'clauses')


def checker_controls():
    cnf, proof = [HERE / ('review-control' + ext) for ext in ('.cnf', '.rup')]
    assert not cnf.exists() and not proof.exists()
    try:
        cnf.write_bytes(b'p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n')
        for data, valid in ((b'1 0\n0\n', True), (b'0\n', False)):
            proof.write_bytes(data)
            p = subprocess.run([HERE / 'drat-trim.exe', cnf, proof, '-I', '-U'], capture_output=True)
            assert (b's VERIFIED' in p.stdout.splitlines()) == valid
            assert bool(p.returncode == 0) == valid
        print('RUP checker accepted the valid control and rejected the unjustified empty clause')
    finally:
        cnf.unlink(missing_ok=True)
        proof.unlink(missing_ok=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    census()
    checker_controls()
