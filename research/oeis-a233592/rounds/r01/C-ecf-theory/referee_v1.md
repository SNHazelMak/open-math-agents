# Referee report v1 on rounds/r01/C-ecf-theory/report.md

Referee role: adversarial, different model family. Date: 2026-12-22.
Referee scripts are in `rounds/r01/C-ecf-theory/referee_v1/`:
- `checks.py` checks C1, C3, C4, C5, C6, C7, C9 and the C2 counterexample. It uses exact arithmetic in Q(sqrt D). Command: `py -X utf8 checks.py` (about 80 s).
- `tree_qs.py` is an independent backward-tree enumerator. It works in Q(S) with exact floors and uses no form calculus. Commands: `py -X utf8 tree_qs.py 80 4` (about 63 s) and `py -X utf8 tree_qs.py 100 3` (about 96 s).

I also re-ran the author's scripts: `exc_scan.py 80 4`, `min_ratio.py 100 3`, `gap_scan.py 60 4` and `rho_tree.py 60 4`.

Numbering: the JSON claim ids C1–C9 follow the report's final claim index. The section numbers in the report body are offset: §C1 corresponds to JSON C1+C2, §C2 to C3+C4, §C3 to C5, §C4 to C6, §C5 to C7 and §C6 to C8+C9. Below I use the JSON ids.

## C1 — reduced forms, Blazys map, order, lattices, theta. Verdict: trivial_or_known (with two errors)

Correct:
- The triangle-inequality characterisation. f(1) < 0 is equivalent to x > 1, and f(-1) > 0 is equivalent to x' > -1.
- The forward formula (A,B,C) -> (C+Bw-Aw^2, w(2Aw-B), Aw^2), which I re-derived. The discriminant scales as Delta_+ = (w/e)^2 Delta.
- The multiplier ring is Z[Ax], since A | v gcd(B,C) and gcd(A,B,C) = 1 give A | v.
- theta = -x/x' = 1 + rho x, and theta is integral iff AC | B^2.
- The homothety b Z + Z x = (b/x_+) L_+.

`checks.py` confirmed these on 3000 random reduced forms with 0 mismatches. All of it is classical bookkeeping. The prompt itself supplied the map, the discriminant scaling and the lattice homothety, and dossier §2(a) already has rho, theta and N(rho x + 1) = 1.

Errors:
1. §C1.4 claims "rho = 2 iff ... iff |x'| < 1/2". This is false. Only rho = 2 ⇒ |x'| < 1/2 holds. Counterexample: the form (1,3,1), with x = (3+√13)/2 and x' ≈ -0.303, is reduced and has rho = 3. The wrong direction is not used later; C3.2 uses only y_i > 1/2 ⇒ rho_i < 2.
2. The statement "Conversely every such triple gives a reduced quadratic" omits the requirement that B^2 + 4AC be a non-square. For example, (2,3,2) satisfies the triangle inequalities but has the rational root x = 2.

## C2 — Galois analogue and backward-tree criterion. Verdict: wrong (as stated); trivial once corrected

"Purely periodic iff the form is (1,q,q)" is immediate from monotone digits plus upstream `periodic_fixed`/`fixed_quad`.

The JSON statement says that eventual constancy with digit q is equivalent to membership in the backward tree under I_U(y) = U(y+1)/y with 1 ≤ U < -y'/(1+y'). The body (§C1.7) adds the floor condition U < y, but then claims: "For every proper preimage of alpha_q the floor bound is implied by the conjugate bound (C2.2)". This is false beyond distance 2. §C2.2 proves it only for distance ≤ 2.

**Counterexample (exact, `checks.py`).** Take q = 3 and y = (alpha_3 - 1)/2. This is the distance-2 node with t = 2, U = 1, and floor(y) = 1. Its conjugate is y' ≈ -0.896, so -y'/(1+y') ≈ 8.6. Hence U = 2 satisfies the conjugate bound, and x = I_2(y) is reduced. However:
- floor(x) = 3 ≠ 2, so x does not map to y.
- The orbit of x has digits 3, 6, 6, 12, 13, 17, 22, 46, ... and is never eventually constant at 3.

`tree_qs.py` finds 152,086 such (node, U) pairs for q ≤ 80 at distance ≤ 4.

The criterion becomes correct, and tautological, once one imposes U ≤ floor(y), equivalently U < y. The author's scripts do impose it, so C8 is unaffected.

The Pell remark is correct: from X^2 - dY^2 = 1, take q = 2X - 2. Then q(q+4) = 4dY^2.

## C3 — one-step and two-step preimages. Verdict: trivial_or_known (correct)

I re-derived every formula:
- The one-step preimage is (t/q) alpha. Its primitive form is (q, qt, t^2)/gcd(q,t^2), with floor t and forward image alpha.
- The two-step preimage is x = (U/t)(alpha - h), with tau = (U/t)(2t-q) and nu = (U/t)^2 (q(t+1) - t^2).
- From x' = (U/t)(alpha' - h) and h - alpha' = alpha - t one gets: x' > -1 iff U < t/(alpha - t).
- The floor condition U < t/(alpha - q) is weaker than this bound.
- t > alpha/2 iff t > q/2 for integer t, because alpha/2 < (q+1)/2.

`checks.py` verified the one-step forms, the iff condition for legality and the rho formula exactly for all q < 120 and all t, U (0 mismatches). This is a routine sharpening of dossier §2(b), which already gives x_{N-1}, x_{N-2} and U h < t.

## C4 — no rho = 2 node at distance 2. Verdict: accept

I checked every line.

Setting rho = 2 in the C3 formula gives U = z(q+z)/(q(q+4) - z^2), where z = 2t - q. With a = (q-z)/2 ≥ 1 (because t ≤ q-1) and b = (q+z)/2 > a, one has q(q+4) - z^2 = 4(ab+a+b) and z(q+z) = 2b(b-a). Hence 2U = b(b-a)/(ab+a+b).

The descent is valid:
1. a((V+1)b+V) = b(b-V), so b | aV.
2. Writing a = δa_1 and b = δb_1 gives b_1 | V. Write V = b_1 V_1.
3. Then a_1((V+1)δ + V_1) = b_1(δ - V_1).
4. Rearranging gives δ(a_1 b_1 V_1 + a_1 - b_1) + V_1(a_1+b_1) = 0.
5. So a_1 < b_1/(b_1 V_1 + 1) < 1, a contradiction.

Exact checks:
- `checks.py`: b(b-a)/(ab+a+b) is never an integer for 1 ≤ a < b < 2500.
- `tree_qs.py`: every rho = 2 node found for q ≤ 100 lies at distance 3 or 4, never 2.

The application to sqrt k needs two facts, both checked. First, x_1 has rho = 2. Second, the least tail index N = 3 forces b_2 ≤ q-1, because x_2 = alpha otherwise.

Caveat on novelty: "no sqrt k has least preperiod 3" is already upstream (`four_to_two`) and dossier §2(b). What is new is the general statement for all reduced quadratics, with a clean proof. This replaces the bounded computation "word length 2: no solutions of (i)" in dossier §2(c).

## C5 — x_1 form; A | 2 iff g | 2a^2 iff x_2 = alpha_{2b_1}. Verdict: trivial_or_known (correct)

The form of x_1, the one-step hitting criterion (B = Aw and C | w^2), the bound tau < x < tau + 1/2 for rho = 2, and the equivalence A | 2 ⟺ g | 2a^2 are all correct. `checks.py` verified them exactly for all nonsquare k < 6000 (0 mismatches).

The good case implying the conclusion is upstream `explicit_two`/`square_ratio`. The converse (N = 2 ⇒ tau_1 = b_1 ∈ Z ⇒ g | 2a^2) is dossier §2(a).

## C6 — embedding condition and A^2 ≤ 4C. Verdict: trivial_or_known (correct; "new constraint" is overclaimed)

The criterion "(A,2C,C) is x_1 of an integer radicand iff there is an a ≤ 2C/A with C | a^2" is precisely dossier §2(c)(ii), with X = C/A. `checks.py` confirmed it for A < 40, C < 200 by building k and recomputing x_1.

A^2 ≤ 4C is just a weakening of g ≤ 2a. Indeed, A^2 ≤ 4C ⟺ g^2 ≤ 4a^2 d, which follows from g ≤ 2a because d ≥ 1. It carries no information beyond §2(c)(ii).

The other ingredients are also already available:
- "Distance ≥ 4" comes from upstream `four_to_two`, whose hypothesis N ≤ 4 was checked.
- "A ≥ 3" is C5.

The report's phrase "the new constraint is the inequality A^2 ≤ 4C on a tree node" overstates the novelty.

## C7 — family (6m+1, 4m+6, 2m+3) with digits 1, m, 4m, 4m+2, ... Verdict: minor

The algebra is correct:
- Delta = 16(2m+1)(2m+3).
- The images are (8, 4(2m-1), 6m+1) and then (2m+1, 4m(2m+1), 8m^2), which is the C3 one-step form with t = 4m and q = 4m+2.
- The embedding fails because a ≤ 2C/A < 2 forces a = 1, and C ≥ 5 does not divide 1.

`checks.py` verified the digits and the non-embedding exactly for m < 400.

Gap: the proof of the first digit derives x < 2 from √D < 2m+5. For m = 1 this gives only x < 19/7. Fix: (2m+1)^2 < D < (2m+2)^2 gives x < (6m+7)/(6m+1) < 2.

Novelty: the family itself is already listed computationally in dossier §2(c). The new contribution is a proof for all m.

## C8 — computed: tree statistics. Verdict: accept (reproduced; extends dossier §2(c) ranges)

I re-ran the author's scripts and they reproduce the stated output:
- `exc_scan.py 80 4`: deep 54, exc only (16, distance 3, A=4, C=5, digits 2,2,12).
- `min_ratio.py 100 3`: deep 58, min 0.8 at (4,5), next 1.7633 at (23,75), q = 96.
- `gap_scan.py 60 4`: max slack 4/7 at (7,8,4), q = 18.

My independent enumerator `tree_qs.py` uses different arithmetic and different pruning (exact floor in Q(S)). It gives the same results:
- q ≤ 80, distance ≤ 4: 54 nodes (42 at distance 3, 12 at distance 4).
- The only node with A^2 ≤ 4C is (4,5) at q = 16. No node is embeddable.
- q ≤ 100, distance ≤ 3: 58 nodes, with smallest ratios 0.8 and then 1.7633.

`rho_tree.py` is buggy: it re-adds the root and reports spurious "depth 2" hits. It is not cited for C8, so this does not matter. The computation is a modest range extension of dossier §2(c), which covered word length 4 only for q < 34.

## C9 — dead end for the 49-analogue of R2. Verdict: trivial_or_known (computation correct)

The arithmetic checks out:
- 1417 = 49·29 - 4.
- 41093 = 29·1417 = 13·29·109 is squarefree and not divisible by 7.
- 1417·1421 = 49·41093.
- The exact digits are 202, 282, 320, 582, 682, 924, 1527, as claimed.

But notes/lania_escape.md already records that c = 7 needs escape depth 5. The failure of a two-step escape for c = 7 is therefore known.

## Overall

The only claim that is new, nontrivial and correct is C4, a clean proof that no rho = 2 state lies at distance 2 in any backward tree. C8 is a correct, independently reproduced computation.

The JSON statement of C2 is false as written: the floor condition is missing, and the body's claim that it is redundant fails at distance ≥ 3 (explicit counterexample above). C1 contains a false "iff" (|x'| < 1/2) and omits the non-square condition. C7 has a small fixable gap at m = 1. C1, C3, C5, C6 and C9 are known or routine.

Overall verdict: **accept** (driven by C4).
