# R1.H1 (x = 6a+6): structural attempt, round r01

Target: close H1, or derive a contradiction with a = sieveGap m being maximal.

Verdict: H1 is NOT closed. What this round gives:

1. PROVED, new necessary condition (Lemma 2, the first-pair inequality). This sharpens extend_both:
   x + L + R + 1 <= q^2, where L (1 mod 6) and R (5 mod 6) are the least j > 1 with j and x + j
   both p-rough. Also L, R, x+L and x+R are all primes >= q.
2. PROVED, new necessary condition (Corollary 3). The private points of the two p_m-slots have a
   fixed shape. When the prime gap is q - p = 4, this gives a rigid normal form: p = 1 (mod 6),
   x in [q^2-3q, q^2-2q-3], and x-pq and x-p^2 are both prime.
3. PROVED, assuming the published Goldbach verification to 4*10^18 (Theorem 4): every counterexample to
   H1 or H2 has p_{m+1} > 2*10^9, that is m >= pi(2*10^9) = 98,222,287. (pi(2*10^9) was recomputed here
   by a segmented sieve.)
4. PROVED, barrier (Propositions 5 to 7). The reflection i -> x-i is a relabelling automorphism of the
   configuration and gives no new constraint. Every 2-class cover is already a translate of a
   "difference cover" C u (C+s) (by CRT), so the "symmetric shape" by itself says nothing either. What
   is really special about the H1 cover is that it is centered and self-referential (s = a+1, window
   symmetric about x/2). For such covers, length >= h-1 with 6h <= q^2 is literally the statement "6h
   is not a sum of two primes both >= q". So maximality of a can enter only through the identity
   h = a+1. Any proof of H1 must either bound a(m) above (Conjecture 6 type) or prove a restricted
   Goldbach statement for the single number x_m = 6a(m)+6.
5. DATA (heuristic support): the centered self-referential cover length g_self(m) is tiny,
   g_self(m) <= 28 for m <= 21 (about 0.2p to 0.4p). A counterexample needs g_self(m) = a(m) >= (pq+q)/6 - 1.

Notation as in context.md: a = sieveGap m, h = a+1, x = 6h, p = p_m, q = p_{m+1}. "Rough" means having
no prime factor in [5, p]. A rough integer n with 1 < n < q^2 that is coprime to 6 is a prime >= q.

## 1. Setup in k-coordinates (PROVED, from the Lean lemmas)

Assume the H1 hypotheses at m, and suppose x is NOT a sum of two primes. Then
p^2 < pq + q <= x <= q^2, so SieveIndex(x/2, m) holds, and the Lean lemma `interior` (b = 0) gives:

(F1) for every k in [1, a], some prime r in [5, p] divides 6k-1 or x-(6k-1).

Define C = { k in Z : some prime r in [5,p] divides 6k-1 }, T = Z \ C, and E = T n (T + h) =
{ k : k in T and k-h in T }. These sets are periodic modulo P' = prod_{5<=r<=p} r. Because
x - (6k-1) = -(6(k-h) - 1), (F1) says exactly

(F1')  E n [1, h-1] = empty.

(F2)  0 in E and h in E. Indeed 6*0-1 = -1. Also 6(-h)-1 = -(x+1) and 6h-1 = x-1, and x-1, x+1 are
primes > p.

The covering slots are A_r = { k = 6^{-1} (mod r) } and B_r = { k = 6^{-1} + h (mod r) }. So the cover
of [1, a] is C u (C + h).

## 2. Lemma 2 (PROVED): the first-pair inequality

Let k_L = max{ k < 0 : k in E } and k_R = min{ k > h : k in E }. These exist because E contains 0 and
is P'-periodic. Write k_L = -l and k_R = h + rho with l, rho >= 1, and set L = 6l + 1, R = 6 rho - 1.

Lemma 2. Under the H1 hypotheses and Goldbach failure for x:

(a) L is the least j = 1 (mod 6), j > 1, such that j and x + j are both rough. R is the least
    j = 5 (mod 6) such that j and x + j are both rough.
(b) x + L + R + 1 <= q^2.
(c) L, R, x + L and x + R are all primes, and L, R >= q. Hence L + R >= 2q + 2, so x <= q^2 - 2q - 3.

Proof.
(a) A negative k is in E iff 6k-1 = -(6|k|+1) is rough and 6(k-h)-1 = -(x + 6|k| + 1) is rough. So
negative elements of E correspond to j = 6|k|+1 = 1 (mod 6) with j and x+j rough. The largest negative
element corresponds to the least such j. The right side is the same: k = h + rho is in E iff
x + 6rho - 1 and 6rho - 1 are rough.

(b) By (F1') and (F2), E n (k_L, k_R) = {0, h}. Choose classes for Coverable(m+1, n) with
n = k_R - k_L - 1, after translating by k_L:
- for 3 <= j <= m: c_j = 6^{-1} - k_L and d_j = 6^{-1} + h - k_L (mod p_j);
- for j = m+1: c = -k_L and d = h - k_L (mod q).

For i in [1, n], put k = i + k_L, which lies in (k_L, k_R).
- If k is not in E, then k is in C (so i = c_j for some j <= m) or k - h is in C (so i = d_j).
- If k is in E, then k = 0 or k = h, and q's classes hit i.

So Coverable(m+1, n) holds, and `le_gap` gives a(m+1) >= k_R - k_L - 1 = h + l + rho - 1. The H1 tail
hypothesis at r = m+1 gives 6 a(m+1) + 7 <= q^2. Therefore 6h + 6l + 6rho + 1 <= q^2, that is,
x + (L-1) + (R+1) + 1 <= q^2.

(c) By (b), L, R, x+L and x+R are all < q^2, > 1, coprime to 6 and rough, hence primes >= q. Also
L = 1 and R = 5 (mod 6), so L != R and L + R = 0 (mod 6). If q = 5 (mod 6), then R >= q and L >= q+2.
If q = 1 (mod 6), then L >= q and R >= q+4. In both cases L + R >= 2q + 2. QED

Comparison. The H1 hypothesis x + 13 + 12 floor((p-1)/6) <= q^2 (from extend_both) is the special
case that uses only L, R > p. Lemma 2 replaces this by the actual first prime pairs (j, x+j) on each
side. These are >= q, and the lemma additionally makes x+L and x+R prime. For q - p >= 4,
L + R + 1 >= 2q + 3 >= 2p + 11 >= 13 + 12 floor((p-1)/6), so Lemma 2 is never weaker. (Remark: the
same argument with t further primes gives a(m+t) >= (gap of E containing the 2t elements nearest
{0,h}). Since p_{m+t}^2 - q^2 grows like 2tp log p, while E-gaps grow like t log^2 p, only t = 1 has
force.)

## 3. Corollary 3 (PROVED): private points of the p_m-slots, and the gap-4 normal form

`slot_essential` is symmetric in its two slot families (swap A and B in two_slots). So both A_p and B_p
(p = p_m) have private points. As in `private_pair`, Goldbach failure, x <= q^2 and the
"rough < q^2 => prime" fact give:

(P_A) x = u + s, where u = 6k-1 is composite, p | u, no other prime in [5,p] divides u, and s is a
prime >= q. Write u = p^e t with t rough. If e = 1, then t > 1 is rough and t < q^2, so t is a prime
r >= q. If e = 2, then t = 1 is impossible (p^2 = 1 mod 6 but u = 5 mod 6), and t >= q gives
p^2 q > q^2 >= x. If e >= 3, then p^3 > 4p^2 > q^2 by Bertrand. Hence u = p r with r prime >= q.

(P_B) x = u' + v, where u' is a prime >= q, v is composite, and p is the only prime in [5,p] dividing
v. By the same case analysis (now v = 1 mod 6, so v = p^2 is allowed), v is p^2 or p r' with r' a
prime >= q.

Together with Lemma 2: p r + q <= x <= q^2 - L - R - 1 <= q^2 - 2q - 3.

Gap-4 normal form. Suppose q = p + 4. If p = 5 (mod 6), then 3 | q, so p = 1 and q = 5 (mod 6). Then
pq + q = q(q-3) = q^2 - 3q, so x lies in [q^2 - 3q, q^2 - 2q - 3].
- From (P_A): p r <= x - q <= pq + q - 3. So r < q + 2 (q - 3 = p + 1 < 2p), and r = q. So u = pq,
  and s = x - pq is a prime in [q, 2q-3].
- From (P_B): if v = p r', then p r' = 1 (mod 6), so r' = 1 (mod 6). Also p r' <= x - q forces
  r' = q = 5 (mod 6), which is a contradiction. So v = p^2, and x - p^2 is prime.
- From Lemma 2: L + R <= 3q - 1, so the first pairs on both sides satisfy L, R <= 2q - 1.

So a gap-4 counterexample makes all of x-1, x+1, x-pq, x-p^2, x+L and x+R prime, with
x in [q^2-3q, q^2-2q-3]. This is not a contradiction. These are prime-constellation conditions that
are heuristically satisfiable. But it pins the configuration down completely at the top prime.

## 4. Theorem 4 (PROVED, assuming the cited computation): the residual starts beyond 2*10^9

Oliveira e Silva, Herzog and Pardi (Math. Comp. 83 (2014) 2033-2060) verified Goldbach for every even
n with 4 <= n <= 4*10^18. The H1 hypothesis x + 13 + ... <= q^2 and the H2 hypothesis x + 11 + ... <= q^2
both give x < q^2. So if q = p_{m+1} <= 2*10^9, then x < 4*10^18, and the conclusion of H1(m) or H2(m)
holds outright. Hence a counterexample to H1 or H2 needs p_{m+1} > 2*10^9, that is
m + 1 > pi(2*10^9) = 98,222,287 (recomputed with a segmented sieve this round), so m >= 98,222,287.
For H1 it also needs a(m) >= (pq+q)/6 - 1 > 6.6*10^17.

This replaces "nothing is known for m >= 22" in context.md. It is not Lean-checkable, since it rests on
the published computation.

## 5. Barrier: why the reflection symmetry (plus private points) cannot force a longer cover

Proposition 5 (PROVED: the reflection is an automorphism). For the 1 mod 6 progression, use
coordinates i = 6k+1, k in [1, a]. Its slots are A'_r = { r | 6k+1 } and B'_r = { r | x - 6k - 1 }.
Let tau(k) = h - k. Then 6 tau(k) + 1 = x - (6k-1), and x - (6 tau(k) + 1) = 6k - 1. So k is in A_r
iff tau(k) is in B'_r, and k is in B_r iff tau(k) is in A'_r. Thus tau is an isomorphism of
incidence structures (window, slots, membership) that preserves adjacency and residue classes.
Statements about multiplicities, private points or slot exchanges in the 1 mod 6 picture are tau-images
of the same statements in the 5 mod 6 picture. Mixing slots of the two pictures inside one progression
gives the twin sieve {6k-1, 6k+1} or the Goldbach sieve of x-2 or x+2. These are the listed dead ends
(other even numbers), and maximality bounds them only by the same a.

Proposition 6 (PROVED: the "difference shape" is no restriction). Take any 2-class cover with classes
c_r, d_r of a window [t+1, t+L]. By CRT, choose integers t0 = c_r - 6^{-1} and s = d_r - c_r (mod r)
for all r. The cover is then the translate by t0 of C u (C + s). (Numerical check: the maximum over s
of maxgap(E_s) equals a(m) for m = 3..7; see the script.) So the H1 cover's "difference/reflection
structure" carries no information by itself. Its only special features are:
- (i) self-reference: s = L + 1 with L the window length;
- (ii) centering: t0 = 0, so the window in i-space is [5, x-7], symmetric about x/2. This is exactly
  where the reflection symmetry lives.

Proposition 7 (PROVED). If 6h <= q^2, then [1, h-1] is contained in C u (C + h) iff 6h is not the sum
of two primes that are both >= q. Proof: any such representation 6h = u + v has {u, v} = {5, 1} (mod 6)
with u in [5, 6h-7]. Also rough-and-< q^2 is equivalent to prime >= q.

Consequences (PROVED). Let g_self(m) = max{ h-1 : [1,h-1] in C u (C+h) }. Then g_self(m) <= a(m).
- H1 holds at m whenever g_self(m) < a(m).
- A counterexample at m forces g_self(m) = a(m) >= (pq+q)/6 - 1. By Prop. 7, it also forces x_m to
  have no representation by two primes > p_m (and p_m < sqrt(x_m) <= p_{m+1}, so "> p_m" is the same
  as ">= sqrt(x_m)").

So H1 is implied by the restricted-Goldbach statement "x_m = 6a(m)+6 is a sum of two primes
>= sqrt(x_m) whenever x_m <= p_{m+1}^2" (only one number per m). Without an upper bound on a(m), any
proof of H1 must prove that statement for every m with a(m) >= (pq+q)/6 - 1.

The maximality of a enters H1 only through h = a + 1. To use it, one must build a cover longer than a
from the centered one, which would itself prove the representation above.

HEURISTIC (not a theorem of this note). Lower-bound sieves for the dimension-2 problem n(x-n) yield
z-rough representations only for z < x^{1/beta_2 - eps}, with beta_2 about 4.27. Here z = sqrt(x), and
the parity barrier also applies. So no known sieve closes the gap, which is consistent with the
earlier finding that the problem needs Conjecture 6 or Goldbach.

## 6. Data (scratch/h1_numerics.py)

| m | p | a(m) | sigma(m): self-referential, any position | g_self(m): centered (H1 shape) | (pq+q)/6 - 1 |
|---|---|---|---|---|---|
| 3 | 5 | 2 | 1 | 1 | 6 |
| 4 | 7 | 4 | 3 | 2 | 13.7 |
| 5 | 11 | 10 | 5 | 3 | 25 |
| 6 | 13 | 24 | 11 | 4 | 38.7 |
| 7 | 17 | 31 | 17 | 5 | 56 |
| 8 | 19 | 42 | 26 | 7 | 75.7 |
| 9 | 23 | 60 | 33 | 8 | 115 |
| 10..21 | 29..73 | 74..436 | (not computed) | 10, 11, 12, 13, 16, 17, 18, 20, 21, 22, 24, 28 | 154..973 |

sigma(m) = max{ L : some gap of E_{L+1} has length >= L } over all window positions (computed over a
full period P'). In the data, both sigma < a and g_self << a. The H1 shape is far from optimal: a
centered cover with x = 6h stops at x of about 2p, as soon as two primes >= q fit into [q, x-q].

## 7. What would close H1 (CONJECTURED)

- Conjecture SR: sigma(m) < a(m) for all m >= 3 (no optimal 2-class cover is self-referential). True
  for m = 3..9. It implies H1 and needs no Goldbach input. But proving it needs either explicit
  lower-bound constructions for a(m) beyond sigma(m), or upper bounds on self-referential gaps. The
  centered case of the latter is Goldbach-strength by Prop. 7.
- Or the bound (B) 6a + 8 < p^2 + q from the sibling note barrier.md (implied by Ziller-Morack
  Conjecture 6).

Dead ends confirmed this round (do not repeat): reflection i -> x-i (Prop. 5); "difference/translation
structure" of the cover (Prop. 6); iterating Lemma 2 over further blocks (Remark in Section 2).

## Referee report (gpt-6.3-astra)

**Minor revision; novel; score 3.** Lemma 2 and Corollary 3 give valid new necessary conditions, not a proof of H1 or H2. The overstatement about what *every* H1 proof must establish should be removed; none of the new conditions depends on it.

1. **Window and extension.** I checked the hypotheses against `upstream_R1.lean`. For $b=0$, `interior` uses the index $k=1,\ldots,h-1$, hence the values $5,11,\ldots,x-7$. The missing indices $0,h$ correspond to $-1,x-1$, with partners $x+1,1$; H1 supplies both endpoint primalities. The two nearest exterior survivors exist by periodicity. In Lemma 2(a) specify $j>1$ for **both** minima. Translating the open interval by $-k_L$ gives exactly $h+\ell+\rho-1$ consecutive positive indices. The stated two classes per old prime are fixed throughout, as are the two classes for $q$ (coincidence would be allowed). The tail at $m+1$ therefore gives $6(h+\ell+\rho-1)+7=x+L+R+1\le q^2$. Only **after** this bound is obtained do all four rough numbers qualify for the primality test. No circular Goldbach input or extra tail assumption is needed.
2. **Private points.** Interchanging the two families in `slot_essential` is legitimate. The untouched partner is prime by roughness, so Goldbach failure makes the hit side composite. Every prime factor of that side is at least $p$; three factors with multiplicity would give at least $p^3>q^2$ by Bertrand. Thus the cofactor is prime, either $p$ or at least $q$; the square is impossible on the $5\bmod 6$ side. For gap four, $p\equiv1\bmod6$ and $p(r-q)\le q-3=p+1<2p$ forces $r=q$ for either nonsquare product. Its residue rules it out on the other side. The stated interval and primalities follow.
3. **Strict improvement.** R1's `extend_both` uses a fixed outer distance, and `rough_product` gives only a square-or-lower-bound alternative. Neither records these first pairs or the gap-four prime tests. For example, $(p,q,x)=(79,83,6702)$ passes the old scalar filters: $6640\le x$, $x+13+12\lfloor(p-1)/6\rfloor=6871\le6889$, both neighbors are prime and no sieving prime divides $x$. But $(L,R)=(127,89)$ gives $6919>6889$, and $x-pq=145$ is composite. This separates the arithmetic filters only; it does **not** assert a value of $a(22)$ or the infinite tail.
4. **Barrier qualifications.** Reflection identifies two different progressions: the midpoint of $[5,x-7]$ is $x/2-1$, and its image is $[7,x-5]$, not itself. It is the index interval that is symmetric about $h/2$. CRT gives the claimed translation, but for a window starting at $t+1$ the normalized offset is $t-t_0$; $t_0=0$ alone does not center an arbitrary window. The list of mixed sieves covers uniform choices of families, not arbitrary per-prime mixtures. Proposition 7 is correct: orient the $5\bmod6$ summand first, and conversely use both rough entries strictly between $1$ and $q^2$. Consequently $g_{\rm self}<a$ and, more strongly, $\sigma<a$ suffice. **Necessity does not follow:** H1 permits a summand $\le p$ and has additional premises besides the lower bound. For illustration $12=5+7$ has a covered interior for $p=5,q=7$ but no two summands at least $7$ (not an H1 instance). Neither the alleged exhaustive proof dichotomy nor the dismissal of all further-block extensions is proved. The gap-growth estimates are heuristic, not uniform bounds.
5. **Computations.** I reran `scratch/h1_numerics.py`: all centered entries through 21, all seven $\sigma$ entries, and the unrestricted maxima through 7 agree, using the supplied $a(m)$ values. The final threshold is $973\frac13$ before rounding. An independent segmented sieve and `primepi` both gave $\pi(2\cdot10^9)=98,222,287$; the adjacent primes are $1,999,999,973$ and $2,000,000,011$, which justify the stated lower bound on $a$. I checked the [published verification's scope](https://sweet.ua.pt/tos/bib/4.12.html), not the full Goldbach computation. Conditional on that input, both upper bounds give the claimed exclusion, with the correct one-based index.
