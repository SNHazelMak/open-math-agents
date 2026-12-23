import ast, pathlib
from fractions import Fraction as F

def T_of(prefix):
    al, be, ga, de = 1, 1, 1, 0
    for x in prefix:
        al, be, ga, de = al*x + be, al*x, ga*x + de, ga*x
    return al, be, ga, de

def AB(n, q):
    A, B = 1, 0
    for _ in range(n):
        A, B = A + B*q, A + B + B*q
    return A, B

root = pathlib.Path(r"research/oeis-a233592/rounds/r01/B-chain")
for f in sorted(root.glob("bs_L*.txt")):
    for line in f.read_text(encoding="utf-8").splitlines():
        if not line.strip().startswith("("):
            continue
        word, q, n, a0 = ast.literal_eval(line.strip())
        if n < 2 or word[0] != 1:
            continue
        prefix, t = word[:-1], word[-1]
        al, be, ga, de = T_of(prefix)
        A, B = AB(n, q)
        eps = 1 if len(word) % 2 == 0 else -1
        Phi_p = A + q*B + eps
        Phi_m = A + (q+2)*B - eps
        # rho = (be/de)^2 * D * Phi_p^2 / (q^2 * Phi_m^2)
        D = q*(q+4)
        rho = F(be, de)**2 * F(D * Phi_p**2, q**2 * Phi_m**2)
        print(word, "q", q, "n", n, "rho", rho, "int", rho.denominator==1, "in(1,4)", 1 < rho < 4)
