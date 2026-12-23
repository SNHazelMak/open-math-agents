# Exact scan of the odd-length distinguished-branch conditions along orbits of sqrt(j^2 u).
# usage: py -X utf8 scan_odd.py U J LMAX
# For each j<=J, k=j^2 u, compute digits b_0..b_{LMAX+1} exactly and, for each odd L in 5..LMAX with
# (L-2)^2 > u, record:
#   egy  : rho = A_{L-1}/P_{L-1} equals j/(j-f) for an integer f>=1   (A-global C4 defect equation)
#   qint : q := 4 k C_{L-1}^2 / (A_{L-1}^2 - k C_{L-1}^2) is an integer (beta_{L-1} = 1+alpha_q)
#   tail : x_{L+1} = alpha_q for an integer q (genuine tail at index L+1)
from math import isqrt, gcd
import sys

def orbit(k, n):
    p, s, d = 0, 1, 1
    out = []
    for _ in range(n):
        m = isqrt(s * s * k)
        b = (p + m) // d
        out.append((b, p, s, d))
        e = p - b * d
        den = s * s * k - e * e
        p2, s2, d2 = b * d * (-e), b * d * s, den
        g = gcd(gcd(p2, s2), d2)
        p, s, d = p2 // g, s2 // g, d2 // g
    return out

def main():
    U = int(sys.argv[1]); J = int(sys.argv[2]); LMAX = int(sys.argv[3])
    Ls = [L for L in range(5, LMAX + 1, 2) if (L - 2) ** 2 > U]
    cnt = {L: [0, 0, 0] for L in Ls}
    hits = []
    for j in range(1, J + 1):
        k = j * j * U
        ob = orbit(k, LMAX + 2)
        b = [o[0] for o in ob]
        # continuants with word b_0..: A_{i+1}=A_i b_i + B_i, B_{i+1}=A_i b_i (same for C,D)
        A, B, C, D = 1, 0, 0, 1
        As, Cs, Ps = [1], [0], [1]
        P = 1
        for i in range(LMAX + 1):
            A, B = A * b[i] + B, A * b[i]
            C, D = C * b[i] + D, C * b[i]
            P *= b[i]
            As.append(A); Cs.append(C); Ps.append(P)
        for L in Ls:
            AL, CL, PL = As[L - 1], Cs[L - 1], Ps[L - 1]
            # rho = AL/PL = j/z  -> z = j*PL/AL
            egy = (j * PL) % AL == 0 and j * PL // AL < j
            Dl = AL * AL - k * CL * CL
            qint = Dl > 0 and (4 * k * CL * CL) % Dl == 0
            # genuine tail at index L+1: x_{L+1} = (q + sqrt(q^2+4q))/2 with q = b_{L+1}
            q = b[L + 1]
            bb, p, s, d = ob[L + 1]
            # x = (p + s sqrt k)/d ; alpha = (q + sqrt(q^2+4q))/2 : need 2p = q d and 4 s^2 k = d^2 (q^2+4q)
            tail = (2 * p == q * d) and (4 * s * s * k == d * d * (q * q + 4 * q)) and b[L] < q
            if egy: cnt[L][0] += 1
            if qint: cnt[L][1] += 1
            if tail: cnt[L][2] += 1
            if egy and qint or tail:
                hits.append((L, j, b[:L + 2], egy, qint, tail))
    print('U', U, 'J', J, 'counts [egy,qint,tail] per L:', cnt)
    for h in hits[:200]:
        print(h)
    print('nhits', len(hits))

if __name__ == '__main__':
    main()
