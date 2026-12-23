"""Direct enumeration for f=3,4. No factorization. Run with py -X utf8 strict_check.py."""
from math import gcd
from pathlib import Path
import json


def all_prefixes(a,f):
    z = a-f
    # 1+5/x+6/x^2+1/x^3 is the largest R5 attainable at first digit x.
    x = a
    while z*(5*x*x+6*x+1) >= f*x**3:
        y = x
        while True:
            # P2 and the maximum R5 at (x,y).
            p = x*y+x+y
            t = p+x+1  # P3(x,y,y)/y
            if z*((y+1)*t+p) < a*x*y*y:
                break
            b = y
            while True:
                q = b*p+y*(x+1)
                U,A,C = a*x*y*b-z*q,z*b*p,z*q
                if U*b > A+C:
                    break
                if U > 0:
                    for d in range(max(b,A//U+1),(A+C)//U+1):
                        w,r = divmod(C*d,U*d-A)
                        if r == 0:
                            assert w >= d
                            for B in range(a,x+1):
                                yield a,B,x,y,b,d,w
                b += 1
            y += 1
        x += 1


for f,limit in [(3,22),(4,96)]:
    rows = [w for a in range(f+1,limit+1) for w in all_prefixes(a,f)]
    strict = [w for w in rows if len(set(w)) == 7]
    assert all(any((w[0]-f)%gcd(i,j) for i,j in zip(w,w[1:])) for w in rows)
    print('f',f,'rows',len(rows),'strict',strict,flush=True)
    if f == 4:
        for filename,expected in [('egypt8_f4.json',rows),('strict_f4.json',strict)]:
            saved = json.loads((Path('..')/filename).read_text())
            assert sorted(expected) == sorted((r['a'],r['B'],*r['I']) for r in saved)
