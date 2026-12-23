# Exact comparison, via integers, of the two thresholds for the tight examples.
# m/theta > ga4/al4  (den>0) and m/theta > sqrt(1-eps) (E>0)
# Compare m^2 * al4^2 ? u * j^2 * ga4^2     and
# m^2 * al4^3 ? u * j * ga4 * (j*ga4 + 2*z) * al4^0
from math import isqrt, gcd

def show(b1, b2, b3, u, t0):
    p = b1 * b2 * b3
    Nu = b2 * (b1 + 1) + b3 * (b1 + b2)
    al4 = p + Nu
    ga4 = b1 * (b2 * b3 + b2 + b3)
    g = gcd(p, al4)
    j = t0 * al4 // g
    z = t0 * p // g
    f = j - z
    m = isqrt(j * j * u)
    # thresholds squared, cleared:
    # den>0 iff m^2 * al4^2 > u * j^2 * ga4^2
    # E>0 iff m^2 * al4^3 > u * j * ga4 * (j * ga4 + 2 * z) * al4 / al4
    # from earlier: E>0 iff m^2 * al4^2 > u * j * ga4 * (j * ga4 + 2 * z)
    den_gap = m * m * al4 * al4 - u * j * j * ga4 * ga4
    e_gap = m * m * al4 * al4 - u * j * ga4 * (j * ga4 + 2 * z)
    print(f"b=({b1},{b2},{b3}) u={u} t0={t0} j={j} z={z} f={f} g={g} m={m} k={j*j*u}")
    print(f"  den_gap={den_gap} e_gap={e_gap} al4={al4} ga4={ga4}")
    print(f"  Nu={Nu} N1={Nu//g} p1={p//g}")

# tight ones from margin.py
for args in [
    (6, 8, 28, 2, 1),
    (6, 9, 21, 2, 1),
    (6, 12, 14, 2, 1),
    (6, 13, 13, 2, 1),
    (10, 15, 33, 2, 1),
    (5, 5, 12, 2, 1),
    (3, 3, 4, 2, 1),
    (9, 9, 10, 5, 1),
]:
    show(*args)
