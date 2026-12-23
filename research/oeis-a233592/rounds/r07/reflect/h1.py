import sys
from math import isqrt
from lib import orbit, isgood
# H1: C_i * frac(x_i) >= 1 for nongood k, i>=3 (claim i>=4; generator says none for i>=3)
K = int(sys.argv[1]); IMAX = int(sys.argv[2])
viol = {}
mins = {}
checked = 0
for k in range(2, K + 1):
    a = isqrt(k)
    if a * a == k:
        continue
    good = isgood(k)
    orb = orbit(k, IMAX + 1)
    bs = [o[1] for o in orb]
    # U_0=1, U_1=a+r ; U_{n+1}=b_n U_n + b_{n-1} U_{n-1}
    U = [(1, 0), (a, 1)]
    for n in range(1, IMAX + 1):
        U.append((bs[n] * U[n][0] + bs[n - 1] * U[n - 1][0], bs[n] * U[n][1] + bs[n - 1] * U[n - 1][1]))
    # sanity: |U_n'| = prod frac(x_i) checked by float for small n
    for i in range(1, IMAX + 1):
        (A, B, C), b, _ = orb[i]
        Ci = U[i][1]
        Dl = B * B + 4 * A * C
        R = 2 * A * (b * Ci + 1) - B * Ci
        ok = R <= 0 or Ci * Ci * Dl >= R * R
        # integer part of C_i*frac: floor((C_i*(B+sqrtD) - 2A b C_i)/(2A))
        val = (Ci * B + isqrt(Ci * Ci * Dl) - 2 * A * b * Ci) // (2 * A)
        key = (good, i)
        if key not in mins or val < mins[key][0]:
            mins[key] = (val, k)
        if not ok and not good:
            viol.setdefault(i, []).append(k)
    checked += 1
print('checked', checked)
for i in sorted(viol):
    print('nongood violations at i', i, len(viol[i]), viol[i][:15])
for key in sorted(mins):
    print('good' if key[0] else 'nongood', 'i', key[1], 'min floor(C_i frac x_i)', mins[key])
