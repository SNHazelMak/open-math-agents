"""c15 certificate v2 (draft 2; fixes review_1 issue 1: every printed decimal threshold is an exact
rational tested against the ball, never a rounded endpoint).  Otherwise identical to certify.py.

c15 certificate (python-flint arb/acb ball arithmetic, 200 bits, single thread).

Claims certified here (each is an enclosure of an exactly defined real number):
  (C1) sigma* := (1/25) sum_z d(z) D_z^dag with d(0)=1, d(z)=26^{-1/2} exp(i theta_z), theta_{-z}=-theta_z,
       theta_z in 2^{-40} Z (explicit dyadics, rounded from the numerical maximiser) is EXACTLY Hermitian,
       trace one and flat.  We enclose tr sigma*, tr sigma*^2, tr sigma*^3, a Rayleigh lower bound for
       lambda_max(sigma*), and all 625 parity values f(w)=tr(sigma* D_{-2w} Pi).
  (C2) For the explicit Gaussian-dyadic vector phi (rounded from the numerical l1 maximiser),
       l1(phi) := sum_{z!=0} |<phi|D_z phi>| / <phi|phi> and P(phi) are enclosed.
  (C3) Alltop: l1 = 120 and P = 49/625 (consistency check of the Hoelder bridge's equality case).
  (C4) Rigorous enclosures of the numerical consequences used in the draft.
The Weyl matrices are rebuilt here from the definition D_{a,b}|x> = w^{3ab+bx}|x+a>, independent of the
floating module (which is used only to read the stored numerical points).
"""
import sys
import time
from itertools import product
from pathlib import Path

import numpy as np
from flint import acb, acb_mat, arb, ctx, fmpq

HERE = Path(__file__).parent
sys.path.insert(0, str(HERE))
import importlib

C = importlib.import_module("aletheia_c15-cubic-bridge_common")

T0 = time.process_time()
ctx.prec = 200
ctx.threads = 1
SCALE = 40
V = list(product(range(5), repeat=2))           # x = (x1, x2), index 5*x1 + x2
Z = list(product(range(5), repeat=4))           # z = (a1, a2, b1, b2)
IDX = {x: 5 * x[0] + x[1] for x in V}
W5 = [acb(arb(fmpq(2 * k, 5))).exp_pi_i() for k in range(5)]   # omega^k exactly enclosed
R = arb(26).rsqrt()


def ezx(z, x):
    a1, a2, b1, b2 = z
    return (3 * a1 * b1 + 3 * a2 * b2 + b1 * x[0] + b2 * x[1]) % 5


def shift(x, a):
    return ((x[0] + a[0]) % 5, (x[1] + a[1]) % 5)


def negz(z):
    return tuple((-u) % 5 for u in z)


def D_np(z):
    M = np.zeros((25, 25), complex)
    for x in V:
        M[IDX[shift(x, z[:2])], IDX[x]] = np.exp(2j * np.pi * ezx(z, x) / 5)
    return M


def show(name, b):
    print(f"{name}: {b.str(25, radius=True)}")


# ---------------- (C1) the dyadic flat Hermitian point ----------------
th_float = np.load(HERE / "aletheia_c15-cubic-bridge_explore3_best.npy")
sig_f = C.sigma_from_d(C.d_from_theta(th_float))
theta_int = {}
maxdev = 0.0
for z in Z[1:]:
    if z < negz(z):
        dz = np.trace(sig_f @ D_np(z))
        maxdev = max(maxdev, abs(abs(dz) - 26 ** -0.5))
        n = int(round(np.angle(dz) * 2 ** SCALE))
        theta_int[z] = n
        theta_int[negz(z)] = -n
assert len(theta_int) == 624
print(f"float |d|-r max deviation at stored point: {maxdev:.2e} (only used to read phases)")

d = {Z[0]: acb(1)}
for z, n in theta_int.items():
    d[z] = R * acb(0, arb(fmpq(n, 2 ** SCALE))).exp()

sig = [[acb(0)] * 25 for _ in range(25)]
for z in Z:
    for x in V:
        # (D_z^dag)_{x, x+a} = omega^{-e(z,x)}
        i, j = IDX[x], IDX[shift(x, z[:2])]
        sig[i][j] += d[z] * W5[(-ezx(z, x)) % 5]
S = acb_mat(25, 25)
for i in range(25):
    for j in range(25):
        S[i, j] = sig[i][j] / 25
S2 = S * S
S3 = S2 * S
tr1 = sum((S[i, i] for i in range(25)), acb(0))
tr2 = sum((S2[i, i] for i in range(25)), acb(0))
tr3 = sum((S3[i, i] for i in range(25)), acb(0))
show("tr sigma*  (exact value 1)", tr1.real)
show("tr sigma*^2 (exact value 1)", tr2.real)
show("tr sigma*^3 real part", tr3.real)
show("tr sigma*^3 imag part (exact value 0)", tr3.imag)
CUBIC_Q = fmpq(96214674810288478, 10 ** 17)        # exact rational threshold
assert tr3.real > arb(CUBIC_Q)
print("certified (exact rational test): tr sigma*^3 > 96214674810288478/10^17 :", tr3.real > arb(CUBIC_Q))
CUBIC_LO = arb(CUBIC_Q)

# Rayleigh lower bound on lambda_max with an exact Gaussian-dyadic vector
evals, evecs = np.linalg.eigh(sig_f)
v = evecs[:, -1]
vb = [acb(arb(fmpq(int(round(c.real * 2 ** SCALE)), 2 ** SCALE)),
          arb(fmpq(int(round(c.imag * 2 ** SCALE)), 2 ** SCALE))) for c in v]
num = acb(0)
for i in range(25):
    for j in range(25):
        num += vb[i].conjugate() * S[i, j] * vb[j]
den = sum((abs(c) ** 2 for c in vb), arb(0))
show("Rayleigh quotient v^dag sigma* v / v^dag v (<= lambda_max)", num.real / den)
print(f"(float spectrum of sigma*: top {evals[-1]:.10f}, second {evals[-2]:.10f}, min {evals[0]:.10f})")

# parity values f(w) = tr(sigma* D_{-2w} Pi), Pi|x> = |-x>
fmax = None
fmin = None
fimag = arb(0)
for w in Z:
    u = tuple((-2 * c) % 5 for c in w)
    tot = acb(0)
    for x in V:
        mx = ((-x[0]) % 5, (-x[1]) % 5)          # Pi|x> = |-x>
        k = shift(mx, u[:2])                     # D_u|-x> = omega^{e(u,-x)} |-x+a_u>
        tot += S[IDX[x], IDX[k]] * W5[ezx(u, mx)]
    fr = tot.real
    fimag = fimag.union(tot.imag) if w != Z[0] else tot.imag
    fmax = fr if fmax is None else (fr if fr.upper() > fmax.upper() else fmax)
    fmin = fr if fmin is None else (fr if fr.lower() < fmin.lower() else fmin)
show("max_w f(w) enclosure (the largest upper endpoint)", fmax)
show("min_w f(w) enclosure (the smallest lower endpoint)", fmin)
show("hull of Im f(w) (exact value 0)", fimag)
print("certified: all 625 f(w) < 1 :", fmax.upper() < 1)
print("certified: all 625 f(w) > -1:", fmin.lower() > -1)
print(f"cpu so far {time.process_time() - T0:.1f}s")

# ---------------- (C2) the explicit l1 vector ----------------
psi = np.load(HERE / "aletheia_c15-cubic-bridge_explore2_bestpsi.npy")
psi = psi / np.linalg.norm(psi)
phi = {x: acb(arb(fmpq(int(round(psi[IDX[x]].real * 2 ** SCALE)), 2 ** SCALE)),
              arb(fmpq(int(round(psi[IDX[x]].imag * 2 ** SCALE)), 2 ** SCALE))) for x in V}


def l1_and_P(ph):
    nrm = sum((abs(ph[x]) ** 2 for x in V), arb(0))
    s1 = arb(0)
    s4 = arb(0)
    for z in Z[1:]:
        c = acb(0)
        for x in V:
            c += ph[shift(x, z[:2])].conjugate() * W5[ezx(z, x)] * ph[x]
        a = abs(c)
        s1 += a
        s4 += a ** 4
    return s1 / nrm, (1 + s4 / nrm ** 4) / 25


L1, Pphi = l1_and_P(phi)
show("l1(phi)", L1)
show("P(phi)", Pphi)
print("certified: l1(phi) > 120614/1000 :", L1 > arb(fmpq(120614, 1000)))
L1C = fmpq(1206142793461521741546664, 10 ** 22) # decimal centre printed above
print("certified: |l1(phi) - 120.6142793461521741546664| < 3e-24 :", abs(L1 - arb(L1C)) < arb(fmpq(3, 10 ** 24)))
L1_Q = fmpq(1206142793461521741, 10 ** 16)     # exact rational strictly below l1(phi)
assert L1 > arb(L1_Q)
print("certified: l1(phi) > 120.6142793461521741 :", L1 > arb(L1_Q))

# ---------------- (C3) Alltop ----------------
alltop = {}
for a, b in V:
    alltop[(a, b)] = W5[(2 * ((a ** 3 + 6 * a * b * b) % 5)) % 5]
L1A, PA = l1_and_P(alltop)
show("l1(Alltop) (claimed exactly 120)", L1A)
show("P(Alltop) - 49/625 (claimed exactly 0)", PA - arb(fmpq(49, 625)))

# ---------------- (C4) consequences ----------------
one13 = arb(fmpq(1, 13))
tgt = arb(fmpq(49, 625))
dmax = 1 - CUBIC_LO   # exact rational: any valid delta satisfies delta <= 1 - tr sigma*^3 < dmax


def eta_root(delta):
    """positive root of 1.5 e^2 + e^3 = delta via interval bisection on the monotone map."""
    lo, hi = arb(0), arb(1)
    for _ in range(120):
        mid = (lo + hi) / 2
        val = 3 * mid ** 2 / 2 + mid ** 3
        if val.upper() < delta.lower():
            lo = mid
        elif val.lower() > delta.upper():
            hi = mid
        else:
            break
    return lo, hi


elo, ehi = eta_root(dmax)
bridgeA_max = one13 + ehi ** 2 / 26
show("delta_max := 1 - (certified lower bound of tr sigma*^3)", dmax)
show("eta(delta_max) upper", ehi)
show("max output of cubic bridge A: 1/13 + eta(delta_max)^2/26 (upper)", bridgeA_max)
show("max output of crude bridge 1/13 + delta_max/91", one13 + dmax / 91)
show("max output of c14 Prop.5: 1/13 + delta_max^2/234", one13 + dmax ** 2 / 234)
print("certified: cubic bridge A can never reach 49/625:", bridgeA_max.upper() < tgt.lower())
holder_max = (1 + arb(24) ** 3 / arb(L1_Q) ** 2) / 25
show("max output of l1-Hoelder bridge B: (1 + 24^3/l1(phi)^2)/25 (upper)", holder_max)
print("certified: Hoelder bridge B can never reach 49/625:", holder_max.upper() < tgt.lower())
show("Lambda lower bound (1 + 120.6142793461521741/sqrt26)/25", (1 + arb(L1_Q) * R) / 25)
# exact-rational re-tests of the decimal caps quoted in draft 2
ETA_Q = fmpq(151399860704254, 10 ** 15)
phiq = arb(ETA_Q) * arb(ETA_Q) * 3 / 2 + arb(ETA_Q) ** 3
print("certified: phi(0.151399860704254) > delta_max :", phiq > dmax)
for name, val, cap in [("cubic Prop.2 cap", one13 + arb(ETA_Q) ** 2 / 26, fmpq(778046891470, 10 ** 13)),
                       ("crude cap", one13 + dmax / 91, fmpq(773390468, 10 ** 10)),
                       ("c14 Prop.5 cap", one13 + dmax ** 2 / 234, fmpq(769292003, 10 ** 10)),
                       ("Hoelder cap", holder_max, fmpq(780098595, 10 ** 10))]:
    print(f"certified: {name} < {cap} :", val < arb(cap), "; and cap < 49/625 :", cap < fmpq(49, 625))
print("certified: Rayleigh > 0.98609629846 :", (num.real / den) > arb(fmpq(98609629846, 10 ** 11)))
print("certified: Lambda > 0.98617625231 :", (1 + arb(L1_Q) * R) / 25 > arb(fmpq(98617625231, 10 ** 11)))
show("49/625 - 1/13 = 12/8125", tgt - one13)
print(f"total cpu {time.process_time() - T0:.1f}s")
