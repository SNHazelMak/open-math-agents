# oeis-a233592 dossier (coordinator, 2026-12-22)

## 0. Target
Blazys digits of sqrt k: x_0 = sqrt k, b_i = floor(x_i), x_{i+1} = b_i/(x_i - b_i). The Lean target is
`OMA.S_oeis_a233592.main`:

> If b is eventually periodic, then it is periodic from index 2.

Equivalently, after the merged reductions: if b_i = q for all i ≥ N (the tail), then b_i = q for i ≥ 2.
Set k = a^2 + g, a = floor sqrt k, 1 ≤ g ≤ 2a. The **good case** is g | 2a^2. Then b_1 = 2a^2/g, q = 2 b_1 and
k q = a^2 (q+4). Upstream proves the good case periodic (`explicit_two`).

Indexing note: preperiod N means b_0 .. b_{N-1} are pre-tail and the tail starts at index N. The claim is N ≤ 2.

## 1. Proved facts, merged upstream (Lean files in research/oeis-a233592/upstream/)
- Digits are positive and nondecreasing. Eventually periodic implies eventually constant = q, and
  x_N = alpha := (q + S)/2 with S = sqrt(q^2+4q) (`periodic_fixed`, `fixed_quad`).
- `terminal_field`: k < (q+1)^2 and k q (q+4) is a perfect square.
- `square_ratio`: if k q = M^2 (q+4) for an integer M, the conclusion holds (the good case).
- `reduced_squarefree_terminal`: if (q+4)/gcd(q,4) is squarefree, the conclusion holds.
- `four_to_two`: preperiod N ≤ 4 implies N ≤ 2. R1 leaves H1 (word length ≥ 5) and H2 (length ≥ 4) open.
- R2: square factors 9 and 25 are excluded. With q(q+4) = c^2 u (u squarefree) and k = j^2 u, we have 0 < j < c.
  So sqrt k = (j/c) S, and there are only c-1 candidate radicands per q. For c = 3 and 5 each candidate escapes above q
  within 2 steps.
- R2.H2.R1: for even q, with w = j(q+2) - c m, we have j < w ≤ c+1. If 2j < w then w does not divide c m. No
  non-integral case remains for c < 8.

## 2. Reformulations (coordinator, unrefereed but checked numerically)
Let tau_i = x_i + x_i' (trace) and nu_i = -x_i x_i' (so nu_i > 0). Let y_i = -x_i' (conjugate). Then
y_0 = sqrt k, y_1 = a/(a+sqrt k) is in (0, 1/2), and y_i is in (1/2, 1) for i ≥ 2. Also y_{i+1} = b_i/(b_i + y_i).

(a) rho_i := tau_i/nu_i = 1/y_i - 1/x_i. This is the unique rational with N(rho_i x_i + 1) = 1.
    rho_1 = 2 (from trace(x_0) = 0), and rho_{i+1} = 2 - tau_i/b_i. The tail starts at i+1 iff rho_{i+1} = 1 and
    x_{i+1} is an algebraic integer. Equivalently: tau_i = b_i and q := b_i^2/nu_i is an integer.
    Backward recursion: tau_{i-1} = b(2 - rho_i) and nu_{i-1} = b^2 (1 + tau_i - nu_i)/nu_i, where b = b_{i-1}.
(b) Backward from the tail: x_{N-1} = (t/q) alpha, and x_{N-2} = (U/t)(alpha - h). Here t = b_{N-1} < q,
    h = q - t, U = b_{N-2}. Real constraints force U h < t, so the prefix strictly increases.
    Preperiod 3 is impossible by size: c(2b-c) < 2 g b (c + bc - b^2).
(c) Chain criterion: a digit word (b_1 .. b_{N-1}; q) gives x_1 = X + Y S in Q(S). It comes from an integer radicand
    iff (i) N(2 x_1 + 1) = 1 and (ii) X = n/d in lowest terms admits an integer a with n | a^2 and a ≤ 2X.
    Then g = a^2/X and k = a^2 + g. Condition (ii) is g ≤ 2a.
    Exhaustive data (scripts/chain.py):
    - Word length 2: no solutions of (i).
    - Word length 3: q < 40 gives 15 solutions of (i), none of (ii), e.g. q=6 word (1,1,4) with X = 5/7.
      A family is (1, m, 4m) with q = 4m+2 and X = (2m+3)/(6m+1).
    - Word length 4: q < 34 gives only (1,1,1,12) at q=18 and (1,1,2,24) at q=30.
    - Word length 5: q < 22 gives none.
    In every case (ii) fails because X is small (about b_1/2) while its denominator is large.
(d) Continuants: U_n := A_n + C_n sqrt k is in Z[sqrt k] with U_0 = 1 and U_1 = a + sqrt k. Also
    U_{n+1} = U_n (b_n + y_n), U_{n-1} = y_n U_n / b_{n-1}, and U_n' = ± prod_{i<n} frac(x_i), so |U_n'| < 1.
    The tail condition is equivalent to U_N alpha being in Z[sqrt k], i.e. U_N Z[alpha] ⊂ Z[sqrt k]. Then U_N lies in
    the conductor ideal of Z[sqrt k] inside Z[sqrt k, alpha]. With P = prod_{i<N} b_i we have
    |N(U_N)| = 2 P s, where s := sqrt k / S = j/c.
    In the good case, U_2 = a (1 + alpha), and 1 + alpha is a unit with norm 1.
(e) Conductor form of the target: let f_0 be the conductor of Z[sqrt k] (4k = f_0^2 d_K) and f_N that of Z[alpha]
    (q(q+4) = f_N^2 d_K). Then s = f_0/(2 f_N), and the target is equivalent to M := s q being an integer, i.e.
    2 f_N | q f_0. Removing the common gcd: F0 = f_0/g and FN = f_N/g are coprime, and the target is 2 FN | q F0.
    Only odd primes p with p^2 | q+4 (so p does not divide q) and p | FN, plus 2-adic cases, can obstruct. Equivalently:
    "if (q+4)/gcd(q,4) has an odd square factor p^2 with v_p(c) > v_p(j), the orbit of (j/c) S never reaches alpha".
(f) Coefficient recursion: write x_i = phi_i + theta_i sqrt k. Then theta_{i+1} = b_i theta_i / E_i with
    E_i = |N(x_i - b_i)| = nu_i + b_i tau_i - b_i^2. In the tail, theta = c/(2j) and E = q. Also s q = P / (2 prod_{i=1}^{N-1} nu_i).
(g) ECF: z = 1/x turns the Blazys map into the Engel continued fraction map T(z) = (1/z - floor(1/z))/floor(1/z)
    (Hartono–Kraaikamp–Schweiger, JTNB 14 (2002) 497–516, notes/HKS2002.txt). They note that F. Ryde,
    "Sur les fractions continues monotones non-décroissantes périodiques", Ark. Mat. 1 (1951) 409–420
    (doi 10.1007/BF02591377), gives a necessary and sufficient criterion, about 2 pages long, for a quadratic irrational
    to have an ultimately periodic MNK expansion. MNK is isomorphic to ECF. Full text not yet obtained (projecteuclid
    and Springer are blocked here).

## 3. Dead ends (do not repeat without a new idea)
- Conjugate (y_i) interval bounds alone: by nijv and mariebks. They force a strictly increasing prefix but don't
  close the problem.
- Single-prime denominator persistence: no prime of den(tau_1) stays in the denominators of (tau_i, nu_i) along the
  orbit (scripts/padic.py, k < 400).
- p-adic monotonicity of theta_i (coefficient of sqrt k): v_p(theta_i) > 0 is common on real orbits
  (scripts/theta_val.py).
- Monotone primitive discriminants: the content e_{i+1} equals b_i off the tail in 18 of 50,000 steps (k < 3000), so
  Delta_i is not monotone.
- Finite searches: no late onset with q ≤ 10^6 (#601877), all (k, q) pairs with q ≤ 25000, k ≤ 2000–3000, or the
  near-square families. The counterexample polarity is open but unpromising.

## 4. Literature (2026-12-22, agent ryde-lit; files in notes/)
- Ryde 1951 (Ark. Mat. 1, 409–420): a necessary and sufficient criterion for ultimately periodic MNK expansions. The
  tail digit sigma = t-2, where (t + u sqrt D)/2 is a power of the fundamental unit of norm 1 (for us: 1+alpha is a unit
  of trace q+2, which is automatic). The remaining conditions are prefix conditions via continuants. It is not a finite
  procedure and gives nothing beyond Mapika's word test. Scan:
  archive.ymsc.tsinghua.edu.cn/pacm_download/116/6862-11512_2007_Article_BF02591377.pdf (download timed out).
- HKS 2002 bijection: phi(z) = 1/(1+z) maps ECF to reduced MNK, with y = b_1/(b_1 + b_2/(b_2 + ...)).
- Mapika, terminal-words.md (notes/mapika_terminal_words.md): an exact per-word test. With word matrix
  [[A,B],[C,D]], E = AD+BC, G = 2BD, H = 2AC, delta = prod of digits, last pre-tail digit t and tail q:
  k C (C t + 2 D) = A (A t + 2 B) and q (E t + G) = H t^2. Writing W = E t + G, W | H G^2, so there are finitely many (t, q)
  per word. The "distinguished" divisor gives t = G/delta and q = H t/(E+delta). Word length 3 is closed on the
  distinguished branch: J = (c+1)(a+1)+1 must divide 2 m^2. Open: the distinguished branch for length ≥ 4 and the other
  divisors for length ≥ 3 (these are R1.H1 and R1.H2).
- lania980 escape notes (notes/lania_escape.md): for fixed odd c, q ≡ c^2-4 mod 2c^2, finite-depth escape is decided on
  arithmetic progressions. c = 7 needs depth 5 and 1,391 progressions. The excluded density of terminal digits is about
  0.8177. The escape depth grows with c, so a uniform-escape proof must use structure, not enumeration.

## 5. New upstream (2026-12-26): StarrySky123123
- #343741 merged reductions/oeis-a233592.R2.H2.R1.H2.R1.lean (copy in upstream/). With t_i = 1 + 1/r_{i+1}, the
  first digit m gives sqrt k = m t_0. Digit d_i maps t_{i+1} back to t_i by the matrix [[d_i,1],[d_i,0]], and the fixed
  point satisfies q t^2 = q t + 1. Separating coefficients gives two integer equations. First hits at indices 0–3 are
  excluded, plus the family d_2 = 2(d_0+1)d_1.
  - H1 (triples a ≤ e ≤ d, d ≠ 2(a+1)e, with the half-digit h and a radicand divisibility) is open.
  - H2 (words n ≥ 4: registers A,B,C,D with A' = (A+B)d, B' = A, C' = (C+D)d, D' = C; C+2D < A; there is h with
    d(n-1) < 2h and h(AD + BC + 2BD) = AC; and for every m ≤ d0, NOT C(C+2D) | m^2 A(A+2B)) is open.
- #349736 merged proofs/oeis-a233592.R2.H2.R1.H2.R1.H1.lean (rigidity). With N = 2(a+1)e, L = N+2a+1 and
  d/N = p/q in lowest terms, the terminal equation gives L^2 = 1 + qz(Lp + q). Then r = L - pqz satisfies
  r^2 - 1 = qz(q - pr). If r > 1, the congruence r ≡ 2a+1 mod q (from L = N + 2a + 1 with q | N) together with size
  forces r = 2a+1, hence d = 2a, a contradiction. So d = N, which contradicts the hypothesis d ≠ N.
