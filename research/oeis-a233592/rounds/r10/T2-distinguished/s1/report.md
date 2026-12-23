# r10 / T2-distinguished / session 1 — the distinguished branch R1.H1 at n = 7, 8

Status: **written incrementally; final summary and session-2 handoff at the end.**
All arithmetic is exact (Python `int`/`Fraction`, `sympy` factorisation). Scripts are in this folder.

Notation follows `submit/oeis-a233592.R1.H1.R1.lean` (Lean `n` = word length `L`), the C1 normal form of
`r09/C-H1-n8` (even `L`), and the inner list of NB19 C1 / r08-test1 C3:
`I = (w_2..w_{L-2})` with `H = a` (even `L`) or `I = (w_1..w_{L-2})` with `k = uH^2`, `u > 1` squarefree
(odd `L`). In both cases `z P(I) = H T(I)`, `0 < z < H <= d_1`, `|I| = L-2` or `L-3` is odd; at `L = 7, 8`
the inner list has five digits.
For the `(L-1)`-digit prefix matrix `M' = [[A',B'],[C',D']]` put `g = gcd(A',C')`, `N = A'/g`,
`h = C'/g`, `omega = N + h sqrt k`, `R = |N^2 - k h^2|`, and `U_i = A_i + C_i sqrt k`, `n_i = A_i^2 - k C_i^2`.

---

## 1. PROVED — the distinguished tail is a single unit identity (both parities)

**Lemma 1 (unit form).** Under the R1.H1 hypotheses (`delta | G`, the radicand equation, positive digits):

* even `L`: `U_L = (z/R) * omega^2`, with `R = k h^2 - N^2 > 0` and `z = pi_{L-1}/C_{L-1}`;
* odd `L`: `U_L = (z sqrt(u)/R) * omega^2`, with `R = N^2 - k h^2 > 0` and `z = H pi_{L-1}/A_{L-1}`.

Equivalently, in coordinates: even `A_L = N sigma + z`, `C_L = h sigma`, `sigma = 2zN/R`;
odd `A_L = 2kzhN/(HR)`, `C_L = z(N^2 + kh^2)/(HR)`.
Since `omega^2/R` has norm 1 and trace `2(N^2 + kh^2)/R = q + 2`, it is the unit `1 + alpha`, so
`U_L = z(1+alpha)` (even) and `U_L = z sqrt(u)(1+alpha)` (odd). For `L = 2` (good case) this is
`U_2 = a(1+alpha)` of `math.md` (d).

*Proof.* Write `M = M' M(s)`, `s = w_{L-1}`, so `(A_L, C_L) = (A's + B', C's + D')`. The Lean lemmas
`even_norm` / `odd_norm` turn `delta t = G` plus the radicand equation into `n_L = z^2` (even) resp.
`k C_L^2 - A_L^2 = u z^2` (odd), with `z` as stated (integral because `u` is squarefree). This is a
quadratic equation in `s`. One root is the pole `s_0 = -D'/C'` (even) resp.
`s_0 = -B'/A'` (odd), at which the column is `(z,0)` resp. `(0, pi'/A')` and the norm identity holds
trivially. Vieta gives the other root:
even `s + D'/C' = 2zA'/(kC'^2 - A'^2)`, odd `s + B'/A' = 2kC'pi'/(A'(A'^2 - kC'^2))`.
Substituting `A' = gN`, `C' = gh`, `A'D' - B'C' = -/+ pi'` gives the stated `A_L, C_L`; expanding
`omega^2 = N^2 + kh^2 + 2Nh sqrt k` gives the unit form. Positivity of `R` is the sign of `n_{L-1}`
(`(-1)^{L-1}`). ∎

Check: `identities.py` verifies both coordinate formulas, and that Lean's radicand equation holds with
`t = G/delta` at the forced rational `s`, on 3600 random words `L = 4..12` (exact `Fraction`).

*Remark.* This is the B-chain "eta = (1+omega)^1" statement (NB6) made explicit at the level of the
last prefix; it is recorded because it gives the clean "omega-chain" below.

## 2. PROVED — the omega-chain at the end of an even word

**Lemma 2.** For even `L >= 6` with the C1 normal form (`e = D'/h`, `eps := g - e`) and `w = w_{L-2}`,
`w' = w_{L-3}`:
```
U_{L-1} = g omega,   U_{L-2} = (e omega + z)/w,   U_{L-3} = (eps omega - z)/w',   U_L = sigma omega + z,
omega^2 = 2N omega + R,   eps h = D_{L-2},
w^2  n_{L-2}  = e g R s + z^2,
w'^2 |n_{L-3}| = eps g R (s+1) - z^2 .
```
*Proof.* `M' = M_{L-2} M(w)` gives `B' = A_{L-2} w`, `D' = C_{L-2} w`, `A' = A_{L-2}w + B_{L-2}`,
`C' = C_{L-2}w + D_{L-2}`; with `B' = Ne + z`, `D' = eh`, `A' = gN`, `C' = gh` this yields
`(A_{L-2},C_{L-2}) = (Ne+z, eh)/w` and `(B_{L-2}, D_{L-2}) = (N eps - z, h eps) = w'(A_{L-3},C_{L-3})`.
Norms: `(Ne+z)^2 - k e^2h^2 = -Re^2 + 2Nez + z^2 = eR(sigma - e) + z^2 = egRs + z^2` using
`R sigma = 2zN`; similarly `(N eps - z)^2 - k eps^2 h^2 = -R eps(eps + sigma) + z^2` and
`eps + sigma = g(s+1)`. ∎ (Checked in `identities.py`.)

**Corollary 3 (end-digit squeeze, both last inner digits).** For `v in {w, w'}`, the part of `v`
coprime to `h` divides `z`. Hence (since `v >= a > z`) **both** of the last two inner digits share a prime
with `h`, with excess valuation over `z`.

*Proof.* `w | eh` and `w | Ne + z`. At a prime `p` with `p ∤ h`: `v_p(e) >= v_p(w)`, so
`v_p(z) >= v_p(w)`. Same for `w'` with `eps` and `N eps - z`. ∎

These are local (per-prime) consequences; by r09 C-H1-n8 C7 they cannot close `n = 8` by themselves.

## 3. PROVED — exact completion normal form for odd `L` (analogue of r09 C-H1-n8 C1)

**Lemma 4.** Odd `L >= 5`, R1.H1 hypotheses, `a >= 2`. With the `(L-1)`-prefix data above,
`R = N^2 - k h^2 > 0`, `z = H pi'/A'` is an integer, and
```
s = 2uHzh/(gR) - B'/A',      t = 2 H g h s / z,      q = 4 k h^2 / R,      q + 4 = 4 N^2 / R,
A_L = 2kzhN/(HR),            C_L = z(N^2 + k h^2)/(HR).
```
Moreover, for `L >= 7`, `0 < R < h^2`, so `R` is the least positive residue of `N^2` modulo `h^2` and
`k = floor(N^2/h^2)` is forced by the prefix (the odd mirror of r09 C1.4, where `k = ceil`).
Conversely, if a nondecreasing prefix with `a >= 2` makes this `s` an integer `>= w_{L-2}`, `t` and `q`
integers with `t < q`, and `k = floor(N^2/h^2)` satisfies `0 < k - a^2 <= 2a` and `k = uH^2` with `z`
integral, then all R1.H1 hypotheses hold except `not Squarefree(...)`.

*Proof.* `s, A_L, C_L` are Lemma 1 (odd case). Then `t = G/delta = 2A'C's^2/(pi' s)` and
`pi' = zA'/H` give `t`. Lean's `q = Ht/(E+delta)` evaluates to `2(N^2+kh^2)/R - 2 = 4kh^2/R`, the trace of
the unit `omega^2/R` minus 2. Residue claim: by NB19 C5 (r06/test1 C5; r09 C3 in the even case) the
hypotheses make the word the genuine Blazys prefix of `sqrt k`, so `sqrt k = M'(x_{L-1})` with
`x_{L-1} > s >= w_0 = a`. Since `L-1` is even, `det M' = +pi'` and
`mu - sqrt k = pi'/(C'(C'x_{L-1} + D')) > 0`, `mu = N/h = A'/C'`. As `pi'/C' = z mu/H < mu`,
`mu^2 - k < 2 mu (mu - sqrt k) < 2mu^2/(a C')`, hence `mu^2 < k aC'/(aC' - 2)` and
`R/h^2 = mu^2 - k < 2k/(aC' - 2) <= 2(a^2+2a)/(a^6 - 2) < 1`, using `C' = C_{L-1} > w_1...w_{L-2} >= a^5`
(`C_2 = w_1`, `C_{i+1} > C_i w_i`). Converse: the Lean divisibility/equation hypotheses are the
integrality of `t`, of `q`, and the radicand equation, which hold by the same rational identities
(checked below); `s <= t` because `t/s = 2Hgh/z > 1`. ∎

Checks (`identities.py`, 3600 random words, `L = 4..12`, both parities, exact): the coordinate formulas,
the Lean radicand equation at the forced `s`, `trace(omega^2/R) = q+2` with Lean's `q = Ht/(E+delta)`,
and `t = 2gNs/z`, `q = 4N^2/R` (even) / `t = 2HC's/z`, `q = 4kh^2/R` (odd).

So **both** parities at every length are the same problem: an Egyptian prefix (`zP(I) = HT(I)`) whose
Blazys rational `mu = N/h` is so close to `sqrt k` that `R = |N^2 - kh^2|` divides `4k` (and makes the
forced last digit `s` an integer `>= w_{L-2}`).

## 4. COMPUTED

**C1. Tail-free integrality of the distinguished `z` never occurs on genuine orbits (L = 4..12).**
`zscan.py`: for every non-good non-square `k = a^2+g` (`g ∤ 2a^2`) with `2 <= a <= 300` (86,294 radicands)
the exact Blazys digits `w_0..w_11` were computed and, for **every** `L = 4..12`, both distinguished
quantities were tested: `aT(w_2..w_{L-2})/P(...)` for even `L` and `HT(w_1..w_{L-2})/P(...)` for odd `L`
(`k = uH^2`). **No integral value occurred.** The same holds for `301 <= a <= 1200` (1,332,955
radicands) for `L = 4..10` (`py -X utf8 zscan.py 301 1200 10`, 157 s). Integrality of `z` is a
*prefix-only* necessary condition (it uses neither `s`, `t` nor `q`), so on this range every length up
to 12 (resp. 10) is excluded without any tail analysis. (r09 C5 had the even `L = 8` case to
`a <= 20000`; NB18 the odd `L = 7` case to `j <= 2*10^6`.)

**C2. The 394 archived `n = 8` local survivors fail the divisor-class test in its strongest form.**
`divtest.py`: for every survivor in `r09/C-H1-n8/local_surv*.json` (recomputing `(N,h,g,e,z)` from the
matrix), **no divisor of `2zN` of any size is `≡ e (mod g)`**; the r09 referee only needed divisors in
`[g d5+e, 2zN]`. `obstruct.py`: for 178 of the 394 there is no single prime power `p^m || g` at which the
class `e mod p^m` is missed by the divisors of `2zN`, so the obstruction is genuinely global (it needs the
divisor lattice of `2zN` and several primes of `g` at once). In all survivors `eps = g - e` is small compared
with `g` (most common values 12, 6, 3, 24, 2), as Lemma 2 predicts (`eps/g = d4 P_3/P_5 ≈ 1/d5`).

**C3. The divisor-class test has no visible structure on general Egyptian prefixes.**
`py -X utf8 classall.py 6`: over **all** 114,487 Egyptian `n = 8` prefixes with `a <= 6` (all
`B in [a,d1]`, no local tests), 171 have some divisor of `2zN` in the class `e mod g` (0.15%), 44 of those
also satisfy `sigma >= g d5 + e`, 38 also make `t, q` integral, and **none** satisfies
`h^2 | N sigma + 2z` (k integral). Cumulative (class / prefixes) by `a`: 2/234, 26/3217, 51/16186,
115/51618, 171/114487. At the observed pass rate (0.15%) one would expect about 0.6 passes among the 394 local survivors, so
their uniform failure is consistent with an independence model and does not by itself indicate a
structural identity. The passes include strictly increasing prefixes, e.g. `a=2, z=1, B=3,
I=(3,6,8,9,10)` and `a=3, z=2, B=3, I=(4,7,20,39,163)`, which pass the class, size and `t, q` tests but fail `h^2 | N sigma + 2z`.

**C4. Odd `L = 7`, `(u,f) = (23,1)`.** `py -X utf8 oddegypt.py 23 1 60`: there is **no** strictly
increasing Egyptian inner word `(c,d,e,b,w)`, `c > H sqrt 23`, `H/(H-1) = P/T`, for any `H <= 60`
(NB13 forces `H >= 25` here). A data point only; genuine orbits are already excluded for
`j <= 2*10^6` by NB18. (The `(17,1)` run was stopped for time.)

**C5. Conductor evolution is not monotone.** `py -X utf8 conductor.py 2000 8 24`: with
`x_i = (X+Y sqrt k)/Z`, the conductor ratio is `f_i/f_0 = YZ/gcd(Z^2, 2XZ, X^2-kY^2)` and
`f_{i+1}/f_i = b_i/gamma_i` with `gamma_i | b_i^2` an integer (13,685 of 13,685 steps, `k < 2000`). The
ratio *decreases* in 419 steps (e.g. `k = 13`: `3, 12, 3`; `k = 21`: `4, 6, 4, 6`), so no per-prime
monotonicity of the conductor gives the target `2 f_N | q f_0` (math.md (e)) directly. This joins the
theta-valuation dead end of math.md §3.

## 5. DEAD_END — "which product of digits plays the role of d?"

At `n = 5, 6` the Lean squeeze is `d^2 | Z = u z^2` with `0 < z < d`, i.e. **an inner digit divides `z`**.
For a five-digit inner list this cannot be generalised using digits and `z` only: the 394 local survivors
(and the r09 C7 example `(7,11,12,17,52,466,949)`) pass every content, vertex and end-digit test
(Corollary 3), yet no inner digit, and no divisor of `z` that is `>= H`, exists (`z < H <= d_1`). By
Lemmas 1 and 4 the only information beyond these local tests is the size of the single integer
`R = |N^2 - kh^2|`, the least positive residue of `∓N^2 (mod h^2)` (equivalently of `∓A'^2 (mod C'^2)`
divided by `g^2`). All the structure found so far (content, the omega-chain of Lemma 2, the end-digit
squeeze) only forces this residue to be divisible by `g^2` and by squares of digit-forced factors; the
resulting lower bound `R >= 1` **is exactly the crude bound** `g d5 + e <= 2zN`, which the survivors
satisfy with room. Hence:

* No generalisation of `d^2 | Z, 0 < Z < d^2` to `n = 7, 8` can use only digits and `z`; a proof must
  bound the actual residue `R` (a Diophantine-approximation statement: `mu = N/h` would have to be a
  near-convergent of `sqrt k` with `R | 4k`). This sharpens r09 C-H1-n8 C7 (which proved insufficiency
  of separate local tests) to all tests that are functions of the prefix's content/divisibility data.
* The natural global replacement, the divisor-class test, behaves like a random event (C3); it is not a
  structural identity that a short Lean proof could exploit.

## 6. CONJECTURED

* **K1 (tail-free).** For every non-good non-square `k` and every `L >= 4`, the distinguished `z` of
  §4 C1 is not an integer. (True for `L = 4` trivially: `z = ac/(c+1)` with `c >= a`. Known for `L = 5, 6`
  only *with* the tail, via the Lean squeeze. Numerically true for `a <= 1200`, `L <= 10`.) K1 implies
  R1.H1 at all lengths. Heuristically the expected number of exceptions is finite and tiny, but K1 looks
  no easier than R1.H1 itself.
* **K2.** For every Egyptian `n = 8` prefix passing the local tests, no divisor of `2zN` is `≡ e (mod g)`.
  True on all 394 known survivors; C3 suggests it is a probabilistic rather than structural fact.

## 7. Summary of the session

* PROVED: Lemma 1 (unit form `U_L = z(1+alpha)` resp. `z sqrt(u)(1+alpha)`, both parities, explicit
  coordinates), Lemma 2 (omega-chain and norm chain at the end of an even word), Corollary 3 (end-digit
  squeeze: the `h`-free part of each of the last two inner digits divides `z`), Lemma 4 (odd-`L` exact
  completion normal form, `k = floor(N^2/h^2)`, `q = 4kh^2/R`). All verified by `identities.py`.
* COMPUTED: tail-free non-integrality of `z` on all genuine orbits `a <= 1200` (`L <= 10`) and
  `a <= 300` (`L <= 12`), both parities; the strongest divisor-class failure for all 394 survivors;
  the class test's pass statistics on all Egyptian prefixes `a <= 6`; conductor non-monotonicity.
* DEAD_END: digit-product squeezes at `n = 7, 8`; divisor-class structure; conductor monotonicity.
* **Not achieved:** a closure of `n = 7` or `n = 8`. Nothing here is claimed to close a board step.

## 8. Handoff for session 2 (precise)

1. **Do not** look for another digit product `D` with `D | z`: §5 shows the only missing datum is the
   residue `R`. Any successful argument must produce a *lower bound* for `R` exceeding
   `2zN/(g d5 + e)` (even) or the odd analogue from Lemma 4 (`s >= w_{L-2}` with
   `s = 2uHzh/(gR) - B'/A'`, i.e. `R <= 2uHzh/(g(w_{L-2} + B'/A'))`).
2. Most promising concrete target: combine `R | 4k` (from `q` integral and `gcd(R,h) = 1`) with the
   approximation `|sqrt k - N/h| = R/(h^2(sqrt k + mu))`, so `N/h` is an ordinary continued-fraction
   near-convergent of `sqrt k` (r07 test2 C4: `(N,h) = m(p_n,q_n) + l(p_{n-1},q_{n-1})` with small `|l|`).
   If one could show that a Blazys rational with the Egyptian property is never an RCF near-convergent
   of `sqrt k` (compare the first two RCF partial quotients of `sqrt(a^2+d)` with `B = w_1`), every
   length would close. Test this first numerically: for the 394 survivors compute the RCF position of
   `N/h` relative to `sqrt(ceil(mu^2))` and `|l|`.
3. Odd `n = 7`: Lemma 4 makes the odd case computable exactly like r09 C1; an Egyptian enumeration for
   the 20 `(u,f)` pairs (`oddegypt.py u f HMAX`) followed by the Lemma 4 completion test would give the
   odd analogue of r09 C6 (local survivors + global test). Speed up `oddegypt.py` (it recomputes
   Fractions; use the integer divisor parametrisation of `egypt8.py` with `cmin = isqrt(uH^2)+1`).
4. If a referee accepts Lemma 1/4, they are short Lean targets (pure ring identities after
   `even_norm`/`odd_norm` in the submitted R1.H1.R1 file), but they do not close a board step by
   themselves.

Files: `zscan.py` (C1), `divtest.py`, `obstruct.py`, `peek.py` (C2), `classall.py` (C3, imports
`r09/C-H1-n8/egypt8.py` read-only; run it with `py -X utf8 -B` so no `__pycache__` is written there), `oddegypt.py` (C4), `conductor.py` (C5), `identities.py`
(Lemmas 1, 2, 4).
