# r06 / test2 — H4 "two-lattice reflection gap" (deep test)

Author: deep researcher (test2), 2026-12-22. Everything below uses exact integer or `Fraction` arithmetic.
Scripts are in this directory: `scan.py`, `verify.py`, and the output `verify_100k.txt`.

## 0. Notation
Here x_0 = sqrt k, k = a^2 + g with 1 ≤ g ≤ 2a, and **nongood** means g ∤ 2a^2. The state at step i is the primitive
form (A,B,C) with A x_i^2 = B x_i + C. So tau_i = Tr x_i = B/A and nu_i = -N(x_i) = C/A. Let y_i = -x_i' be the conjugate
of x_i, with b = b_i. Then
- D = C + Bb - A b^2 = -F(b,1) > 0, and M = 2Ab - B.
- The next state is (D, bM, A b^2) divided by its content.
- E_i = D/A = |N(x_i - b_i)|.
- U_i = A/gcd(A,B^2), and V_i = D/gcd(D,bM) = den tau_{i+1}.
- R_i := tau_i^2/nu_i = B^2/(AC).

An **event** at index j ≥ 1 means tau_j ∈ Z. For an event, set Q_j := b_j^2/nu_j ∈ Q_{>0}. Also
alpha_Q := (Q + sqrt(Q^2+4Q))/2 for rational Q > 0, so alpha_Q^2 = Q(alpha_Q + 1).

## 1. PROVED

### T1 (event lemma). Let i ≥ 1.
(a) tau_i ∈ Z ⇔ tau_i = b_i ⇔ frac(x_i) = y_i.
(b) If tau_i ∈ Z, then x_{i+1} = alpha_{Q_i}, i.e. tau_{i+1} = nu_{i+1} = Q_i = b_i^2/nu_i.
(c) Two consecutive events at i and i+1 occur ⇔ Q_i ∈ Z ⇔ the constant tail starts at i+1. If the least tail index
    is N (with N ≥ 2), then N-1 is an event with Q_{N-1} = q.
(d) An event occurs at j = 1 ⇔ k is good. Hence a nongood tail has N ≥ 3.

*Proof.* b_0 = a ≥ 1, and x_1 = a/(sqrt k - a) > a, so every b_i ≥ 1 and x_{i+1} > b_i.
- y_1 = a/(a+sqrt k) ∈ (0,1/2), and y_{i+1} = b_i/(b_i+y_i) ∈ (0,1). So for i ≥ 1, both f = frac x_i and y_i lie in
  (0,1). Since tau_i = b_i + f - y_i, (a) follows.
- If f = y, then E = (x-b)(b+y) = y(b+y) = nu. So tau_{i+1} = b(2b - tau)/E = b^2/nu and nu_{i+1} = b^2/E = b^2/nu, which
  gives (b).
- For integral Q, alpha_Q ∈ (Q, Q+1) is fixed by x ↦ Q/(x-Q), which gives the tail. Conversely, x_{N-1} = t + t/alpha_q
  = t alpha_q/q has trace t and nu = t^2/q. Two consecutive events give Q_i = tau_{i+1} ∈ Z.
- For (d): tau_1 = 2a^2/g.
∎

### T2 (H4 dictionary; identities valid for every state with D > 0)
(I1) V_i = A_{i+1}/gcd(A_{i+1},B_{i+1}), so U_{i+1} | V_i.
(I2) R_{i+1} = M^2/(AD), and U_i | den R_{i+1}.
     Proof: M ≡ -B (mod A), so gcd(A,M^2) = gcd(A,B^2). For integers A, D ≥ 1 and any X, A/gcd(A,X) divides
     AD/gcd(AD,X); compare v_p of both sides in three cases.
(I3) At an event j: U_j = 1 (since A | B), R_j = Q_j, V_j = den Q_j. Also x_{j+1} = alpha_{n/d} has primitive form
     (d,n,n), so U_{j+1} = d = V_j. With (I2) at i = j-1: **U_{j-1} | den Q_j** (the pre-event index divides the event
     denominator). This is the precise "reflection pulled back one step".
(I4) U_i = V_{i-1}/gcd(V_{i-1}, h_i) with h_i = gcd(A_i, B_i).
     The proposal's "complementary divisibilities" are identities: with A = hv and B = hp, we get U = v/gcd(v,h),
     v | Uh, gcd(D,h) = gcd(C,h) = 1, and D | Vb(2vb-p) by the definition of V. They carry no extra information.

### T3 (strength of H4: the "first lemma" contains the conjecture)
Suppose a nongood orbit has least tail index N. By T1(d), N ≥ 3.
- At i = N-1: (U,V) = (1,1).
- At i = N-2 ≥ 1: V = den tau_{N-1} = 1, and U_{N-2} | den Q_{N-1} = 1 by (I3).

So even the weak form "U_iV_i ≥ 2 for all i ≥ 1", or the first half "V_i = 1 ⇒ U_i ≥ 2", already implies
OMA.S_oeis_a233592.main. H4 (with ≥ 3) is a **strict strengthening of the full conjecture**, not a stepping stone.

### T4 (H4 at i = 1, all nongood k; sharp)
Let e = gcd(g,a^2), G = g/e and n = a^2/e. The state x_1 has primitive form (G, 2n, n) with gcd(G,n) = 1, and
nongood ⇔ G ≥ 3. Then U_1 = G/gcd(G,4), which is ≥ 3 unless G ∈ {4,8}.
- **G = 4.** Here n is odd and n ≥ 2a ≥ 5. We have x_1 = alpha_n/2, b_1 = (n-1)/2, D = 2n-1 and bM = (n-1)(n-2).
  So V_1 = (2n-1)/gcd(2n-1,3) ≥ 3.
- **G = 8.** Here n is odd and n ≥ 4a ≥ 16, so U_1 = 2.
  - If n = 4s+1: b_1 = s, D = 6s+1, bM = 2s(4s-1), and V_1 = (6s+1)/gcd(6s+1,5) ≥ 5.
  - If n = 4s+3: b_1 = s+1, D = 2s+1, bM = 2(s+1)(4s+5), and V_1 = (2s+1)/gcd(2s+1,3) ≥ 3.
  (The floors use sqrt(n^2+8n) ∈ (n+3, n+4) for n ≥ 5.)

Hence U_1V_1 ≥ 3, with equality at k = 7 (G = 3, V_1 = 1). ∎ The G = 4 family is exactly the U_1 = 1 states
(k = 13, 29, 53, ...).

### T5 (H4 at i = 2 in the event case)
If V_1 = 1 (event at 2), then G ∉ {4,8} by T4, so U_1 ≥ 3. By (I3), V_2 = den Q_2 ≥ U_1 ≥ 3, and U_2 = 1. ∎

### T6 (gap-2 event propagation; valid for any chain of real quadratic states with y ∈ (0,1))
Suppose j and j+2 are both events, and Q_j = n/d in lowest terms. Then **d | den Q_{j+2}**.

*Proof.* We have x_{j+1} = alpha_Q. Put b = b_{j+1} and E = Q(1+b) - b^2 > 0. Then tau_{j+2} = b(2b-Q)/E and
nu_{j+2} = b^2/E. At the event, Q_{j+2} = tau_{j+2}^2/nu_{j+2} = (2b-Q)^2/E = (2bd-n)^2/(d m), where
m = n(1+b) - b^2 d ∈ Z_{>0}. Since gcd(d, 2bd-n) = gcd(d,n) = 1, the claim follows. ∎

Corollaries:
- (a) Along a chain of events spaced exactly 2 apart, den Q is nondecreasing in divisibility. The H4 pairs run
  (1,d), (d,1), (1,d') with d | d', so a gap ≥ 3 propagates along such chains.
- (b) At a least tail N ≥ 4, neither x_{N-2} nor x_{N-3} has integral trace. An event at N-3 would give Q_{N-3} ∈ Z,
  hence an earlier tail.
- (c) The terminal event is therefore always isolated (no event two steps before it). Consequently the conjecture is
  equivalent to: *every isolated event j ≥ 2 on a nongood orbit has Q_j ∉ Z*. By (I3), a sufficient condition is
  U_{j-1} ≥ 2 at isolated pre-events.

## 2. COMPUTED (exact)
- T4 formulas were checked exactly for all nongood k ≤ 2·10^5: the state form (G,2n,n), U_1 = G/gcd(G,4), and the
  G = 4 (1194 cases) and G = 8 (973 cases) formulas for b_1, D and V_1. 0 failures, and U_1V_1 ≥ 3 throughout.
- `verify.py 100000 12` (all non-square k ≤ 10^5, i ≤ 11; output in `verify_100k.txt`):
  - 1,096,524 checks of T1(a), (I1) and (I2), and 2,771 event checks of (I3) and of U_{j-1} | den Q_j. 826 gap-2
    pairs were checked for T6. **0 violations.**
  - No event has integral Q, i.e. no tail.
  - Gaps between consecutive events on real nongood orbits: **only gap 2 occurs** (826 pairs).
  - First event index: j = 2 (1081 orbits), 3 (844), 4 (17), 5 (3). No event occurs at j ≥ 6 within i ≤ 11.
  - min U_iV_i by i = 1..10: 3, 3, 4, 5, 7, 623, 315, 27479, 5001344, 10001989. At i = 11 it is ≥ 10^9 (the script's
    sentinel was never undercut).
- Exceptional low products (`scan.py 20000 12`):
  - k = 7: (U,V) runs (3,1), (1,3), (3,2), (1,141). Q_2 = 100/3, and U_1 = 3 = den Q_2.
  - k = 33: (2,37), (37,4), (4,1), (1,8), (8,8). U_3 = 4 | den Q_4 = 8.
  - k = 2345: (41,8), (4,1), (1,4), (4,1049). U_2 = V_1/2 = 4 = den Q_3.
  - The descent loses a factor exactly through gcd(V_{i-1}, h_i) in (I4). Late U = 1 states also occur after large V:
    k = 133 at i = 6 (V_5 = 5 | h_6 = 95) and k = 31 at i = 8 (V_7 = 40 | h_8 = 80). Each is followed by V ≥ 19457.

## 3. DEAD_END / precise failure of the descent
- **D1 (no local descent).** Take the fake (i)-orbit with q = 6 and word (1,1,4). Here x_1 has rho = 2 and
  nu_1 = 5/7, and no integer a has 5 | a^2 with a ≤ 10/7, so (ii) fails and there is no integer radicand. Along it, (U,V) goes from (7,2) at i = 1 to (1,1) at i = 2, and the tail
  follows. Every state there is a legitimate quadratic state with y ∈ (0,1). So no lemma of the form "state property
  P plus UV ≥ 3 ⇒ next UV ≥ 3" can hold unless P encodes the integrality of k (dossier condition (ii)).
- **D2 (events alone do not carry the invariant).** From an arbitrary alpha_{n/d}, the next event at distance
  s ≥ 2 usually loses d: for d < 60, the counts are 926/967 at s = 2, 411/430 at s = 3, and so on. Worse,
  alpha_{8/7} reaches an integral tail (Q = 4) in 2 steps, and 34 such (n,d) with d < 40 were found. T6 is sharp in
  gap: it holds only at gap 2.
- **D3 (the first denominator G is not remembered).** G divides den Q_2 when the first event is at 2 (T5). It fails
  for later first events: k = 2345 (G = 41, den Q_3 = 4), k = 13 (G = 4, den Q_3 = 17), k = 186 (G = 17,
  den Q_4 = 6959).
- **D4.** The proposal's divisibilities (v | Ug, D | Vb(2vb-p), gcd(D,g) = 1) are tautologies (T2, I4) and supply no
  descent.

## 4. CONJECTURED
- H4 itself: U_iV_i ≥ 3 for i ≥ 1 on nongood orbits. It is stronger than the main conjecture (T3) and supported by
  §2.
- E-gap: on real nongood orbits, consecutive events are exactly 2 apart, and all events occur at j ≤ 5. Together with
  T6, the first part would reduce the conjecture to the first event. Even so, "den Q ≥ 2 at the first event" remains
  open, and is the whole difficulty (T6c).
- Pre-event gap: V_i = 1 ⇒ U_i ≥ 3 for i ≥ 1. With (I3) this gives every event den Q ≥ 3, hence the conjecture.

## 5. Verdict
H4 gives a clean dictionary: events are integral traces, (I1) to (I4) hold, and the identity U_{j-1} | den Q_j is the
"pulled-back reflection". It proves the gap at i = 1 (sharp), and at i = 2 on the event branch. It also proves a
genuine but local propagation law (T6) at gap 2. The proposed global descent fails. UV is not inductive (D1), event
denominators are not inductive beyond gap 2 (D2), and the initial index G is forgotten (D3). The decisive missing input
is an arithmetic reason why an *isolated* pre-event state on an integer-radicand orbit has U ≥ 2. That is equivalent
to the conjecture itself. No board step is closed.
