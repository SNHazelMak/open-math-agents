# H2: interlacing a private point with exterior prime pairs

Status: PROVED necessary conditions, not a proof of H2.

Use the H2 hypotheses from `notes/upstream_R1.lean`, and suppose that x has
no Goldbach representation. Write

    a = sieveGap m,   x = 6a+8,   p = primeAt m,   q = primeAt (m+1),
    E = q^2-x,        P = {primes from 5 through p}.

In particular p >= 5, p^2+q <= x < q^2, x-1 is prime, and x is coprime
to every member of P. Call an integer clean if no member of P divides it.

## Result

Let s be the least prime >= q congruent to 5 mod 6 for which x+s is prime.
It exists under the counterexample assumption. In fact:

1. `2s+1 <= E`. There is another prime `s' > s`, also 5 mod 6, such
   that `s' <= E` and `x+s'` is prime or equals `q^2`.
2. There are primes t and y with

       x = p*t + y,     t = p or t >= q,     t = p (mod 6),
       y >= q,          y = 1 (mod 6).

   They can be chosen so that

       s < y    or    (p = 5 (mod 6) and x+p is prime).

In particular, if `p = 1 (mod 6)` or `x+p` is composite, then

    p^2 + s + 2 <= x <= q^2 - 2s - 1,
    3s + 3 <= q^2 - p^2.

If in addition `x-p^2` is not prime, replace `p^2` in both inequalities
by `p*t0`, where t0 is the first prime >= q congruent to p mod 6
(its existence in this case follows from part 2).

Thus, for example, in the square-only range `x < p*q+q` with p equal
to 1 mod 6, one needs a prime difference pair `(s,x+s)` with
`q <= s < x-p^2`. The strict comparison is a consequence of maximality
at m, not just of counting positions at the next prime.

## Proof: exterior order statistics

Use the integer coordinate n = 6i+1. The old slots for each r in P are

    A_r: r divides n,       B_r: r divides x-n.

These are single residue classes of i since `gcd(6,r)=1`. The indices
1 through a are covered: both n and x-n are 1 mod 6, at least 7 and
less than `q^2`, so a composite among them has a factor in P. At least
one is composite by Goldbach failure. This is also R1 `interior` with
`N=x/2`, `b=1`; its SieveIndex hypotheses hold by the displayed bounds.
The indices 0 and a+1, corresponding to 1 and x-1, are uncovered.

List in increasing order all numbers

    s_j = 6k_j-1,   k_j >= 0,   with s_j and x+s_j clean.

Here `k_0=0`, `s_0=-1`; there are infinitely many since the clean
conditions repeat when k increases by the product of P. The uncovered
positions to the left and right are precisely `-k_j` and `a+1+k_j`,
respectively. They correspond to the two orders of `(-s_j,x+s_j)`.

More generally let `Q_h = primeAt (m+h)` for any h >= 1. For every
pair of nonnegative integers u,v with `u+v=2h` we have

    x + s_u + s_v + 1 <= Q_h^2.                              (1)

Indeed, assign the 2h new slots one each to the first u uncovered
positions on the left and the first v on the right, counting from j=0.
All positions strictly between `-k_u` and `a+1+k_v` are now covered.
This gives `sieveGap (m+h) >= a+k_u+k_v`: translate the whole interval
and all classes by the same integer to start at 1. The tail hypothesis
`6*sieveGap (m+h)+7 <= Q_h^2` gives (1).

For h=1 take `(u,v)=(1,1)` and `(0,2)`. This gives `2s_1+1 <= E`
and `s_2 <= E`. Both positive s_j here are 5 mod 6 and less than `q^2`,
so cleanliness makes them primes >= q. The numbers x+s_j are 1 mod 6
and at most `q^2`, strictly less for j=1. A composite clean number
coprime to 6 in this range must equal `q^2`, by its least prime factor.
Thus `s=s_1` and `s'=s_2` prove part 1: a smaller prime >= q giving a
prime x+s would also be a clean pair.

## Proof: moving a slot and sliding the window

Let Y consist of the values n in the interior at which `B_p` is the
only hitting slot. This set is nonempty by maximality: otherwise move
`B_p` to the residue of the right endpoint and cover a+1 positions.
Put `y=max Y`. It is clean and 1 mod 6 in `[7,x-7]`, hence prime >= q.
The number x-y is divisible by p and by no smaller prime. It cannot be
prime by Goldbach failure. Write `x-y=p*t`, where `t>1`. If t were
composite, it would be at least `p^2`. But Bertrand's postulate at
`p>=5` gives `q<2p`, so `t<q^2/p<4p<p^2`. Thus t is prime equal to p
or at least q, and `p*t = 1 (mod 6)` gives `t = p (mod 6)`.

Now move just `B_p` to the class `n = x-1 (mod p)`. Discard the
prefix through n=y and consider the following new interval, step 6:

    y+6, y+12, ..., x-1, x+5, x+11, ..., x+y-2.

Equivalently the indices are `d+1` through `a+1+d`, where `d=(y-1)/6`.
There are a+1 terms. All retained interior terms remain covered by
the definition of y, and the moved slot covers x-1. Consequently some
term `x+w`, with `w=6j-1`, `1 <= j <= d`, is uncovered. In particular

    5 <= w <= y-2,    x+w is clean,    no r in P except possibly p divides w.

If `y>s` we are done. Otherwise `w<s`, so w cannot be clean by the
minimality of `s_1`. Hence p divides w. But

    w < s <= (q^2-x-1)/2 < q^2/2 < p*q,

using Bertrand again. Every prime factor of w is at least p. Writing
`w=p*z`, we have `z<q`, so z is 1 or p (a composite would be at least
`p^2>q`). The option `w=p^2` is 1 mod 6, not 5. Thus `w=p`, p is
5 mod 6, and x+p is prime because it is clean, 1 mod 6 and below
`x+s<q^2`. This proves part 2 and the claimed inequalities, since
`y>s` implies `y>=s+2`.

The exceptional alternative is real as a slot obstruction: at n=x+p
the deleted `B_p` used to hit, and the replacement at x-1 cannot
hit there since `p` does not divide `p+1`. One cannot simply infer
`s<y` in that case.

## Scope

No conjectural estimates were used. The argument permits independent
slot choices and uses one asymmetric change rather than translating
both slots of a prime together. It does not rule out a private partner
y beyond the first exterior prime pair, or the exceptional loss at
x+p. No contradiction for all H2 configurations follows here.

## Referee report (claude-opus-5.5)

Verdict: accept (minor presentation points only). Score 3, novel.

Checked line by line against `notes/upstream_R1.lean` (H2, `interior`, `slot_essential`,
`private_pair`, `rough_product`, `extend_both`, `future_gaps`).

Setup. With b = 1, R1 `interior` covers i in [1,a] using n = 6i+1 and x-n = 6(a+1-i)+1; the
classes A_r: r | 6i+1 and B_r: r | x-6i-1 are single residue classes of i (gcd(6,r)=1, as in
`slot_mod`). Index 0 (n=1) and index a+1 (n=x-1) are uncovered because x-1 = 6a+7 is a prime > p.
Goldbach failure is only used as the counterexample hypothesis (no circularity).

Exterior positions. At index -k, n = -(6k-1) = -s, x-n = x+s; at index a+1+k, n = x+s, x-n = -s.
So both are uncovered iff s and x+s are clean. Re-checked by brute force for P = {5,7,11,13},
all x = 2 mod 6 below 3000 coprime to P, k < 200: 0 mismatches. Infinitude via period 6*prod(P) is fine
(k = 0 is clean because x-1 is a prime > p).

Inequality (1). Putting the 2h new slots on the first u left and first v right uncovered positions
(j = 0..u-1, 0..v-1) covers indices -k_u+1 .. a+k_v, length a+k_u+k_v; translation gives
sieveGap(m+h) >= a+k_u+k_v. With 6 sieveGap(m+h)+7 <= Q_h^2 (this is exactly the H2 tail hypothesis)
and 6a = x-8, 6k = s+1: x + s_u + s_v + 1 <= Q_h^2. Correct, no off-by-one. (u,v) = (1,1) gives
2s_1+1 <= E; (0,2) uses s_0 = -1 and gives s_2 <= E. Since s_1, s_2 < q^2 are clean and 5 mod 6 they are
primes >= q; x+s_1 < q^2 is prime; x+s_2 <= q^2 is prime or q^2. Identification s = s_1 is correct in both
directions. Part 1 is correct; it strictly sharpens the R1 bound x + 11 + 12 floor((p-1)/6) <= q^2
(that bound only uses `outer_hit`, i.e. s_1 > p).

Private point of B_p. Moving B_p to the class of index a+1 gives Coverable m (a+1) if B_p had no private
point: valid (the symmetric counterpart of R1 `private_pair`). y = max Y is clean, 1 mod 6, in [7,x-7],
hence prime >= q; x-y = p t with t having no prime factor in P \ {p}, not 2, 3; t < q^2/p < 4p <= p^2
(Bertrand q < 2p, rechecked numerically to 10^6, true in general), so t is prime, t = p or t >= q, t = p mod 6.
This is essentially R1 `rough_product` on the B side (not new by itself).

Sliding window. Indices d+1..a+1+d (d = (y-1)/6), a+1 terms. Interior indices d+1..a have n > y, so
B_p is not their unique hitter: still covered after B_p is removed. Index a+1 (n = x-1) is hit by the
moved B_p. Maximality at m (two fixed classes per prime, run of a+1 consecutive indices) forces an
uncovered index a+1+j, 1 <= j <= d, i.e. w = 6j-1 in [5, y-2] with x+w clean (A_r, all r, incl.
unchanged A_p) and no r in P \ {p} dividing w (B_r, r != p). Correct. If y < s (y != s by residues mod 6),
then w < s_1 so w is not clean, so p | w; w < s <= (E-1)/2 < q^2/2 < pq gives w = p z with z < q, z in
{1, p}; w = p^2 is 1 mod 6, so w = p, p = 5 mod 6, and x+p is clean, 1 mod 6, below q^2, hence prime.
Correct. Consequences: y >= s+2, x = pt+y >= p^2+s+2, combined with x <= q^2-2s-1 gives 3s+3 <= q^2-p^2;
when x-p^2 is not prime, t != p so t >= t0. In the square-only range x < pq+q, t = p is forced, so
y = x-p^2 and q <= s < x-p^2. All correct.

Hypotheses. Only uses: tail hypothesis at m+1 (and m+h), maximality of sieveGap m, x-1 prime, x < q^2,
Goldbach failure. Nothing of H2 was silently strengthened; the claimed conditions are consequences of the
H2 hypotheses plus Goldbach failure. No confusion of i (progression index) with n = 6i+1 found.

Novelty / value. The exterior order-statistic inequality (1) (with s_1 identified as a prime >= q with
x+s_1 prime) and the one-slot slide giving y > s (outside the p = 5 mod 6, x+p prime exception) are not in
context.md, LEARNINGS.md or upstream_R1.lean. They are correct new necessary conditions that strictly shrink
the H2 residual (both the lower bound on x - p^2 and the upper bound on x). They do not close H2, and no
Jacobsthal-type bound follows, so this is not a 4.

Minor points: (i) state explicitly that "the hypothesis at m+h" is the H2 tail hypothesis
(for all r > m, 6 sieveGap r + 7 <= primeAt r^2), not a new assumption; (ii) the h >= 2 cases of (1)
are stated but unused; (iii) note that 6a+5 not prime is not used.
