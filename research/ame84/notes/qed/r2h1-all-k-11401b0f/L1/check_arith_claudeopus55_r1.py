"""Redundant exact sanity checks of the elementary arithmetic used in
L1/proof_claudeopus55_r1.md. The proof does not depend on this script;
every fact below is also proved by hand in the proof file."""
from itertools import product
from math import comb

out = []

# (a) Endpoint k' = 1 (used for k = 1 on C and k = 255 on the complement):
#     15 companions, each contributing <= 1 agreement, versus 6*(4-1) = 18.
companions = 1 * 4**2 - 1
needed = 6 * (4 * 1 - 1)
out.append(f"(a) companions={companions}, agreements needed={needed}, contradiction={companions < needed}")

# (b) d = 1 transport: 35 triples * C(3,2) = 105 versus C(7,2) + (m-1) with m <= 4^3.
lhs = comb(7, 3) * comb(3, 2)
rhs = comb(7, 2) + (4**3 - 1)
out.append(f"(b) lower={lhs}, upper={rhs}, contradiction={lhs > rhs}")

# (c) d = 2 transport: integer m with 15m <= m^2 + 5m and 3m^2/2 <= m^2 + 5m.
ms = [m for m in range(1, 200) if 15 * m <= m * m + 5 * m and 3 * m * m <= 2 * (m * m + 5 * m)]
out.append(f"(c) admissible m from the two quadratic bounds: {ms}")

# (d) minimum of sum of squares of 4 nonnegative integers with sum 10.
best = min(sum(c * c for c in cs) for cs in product(range(11), repeat=4) if sum(cs) == 10)
out.append(f"(d) min sum of squares (4 parts, total 10) = {best}; 6*{best} = {6*best} vs upper 10^2+5*10 = {150}")

# (e) C(t,2) <= t exactly for t in 0..3.
out.append(f"(e) C(t,2)<=t for t=0..3: {all(comb(t,2) <= t for t in range(4))}; fails at t=4: {comb(4,2) > 4}")

text = "\n".join(out)
print(text)
with open(__file__.replace(".py", "_output.txt"), "w", encoding="utf-8") as fh:
    fh.write(text + "\n")
