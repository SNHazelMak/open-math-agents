# Referee report: c3/test1 (H5, maximum bounded-exponent abelian subgroups)

Referee role: adversarial and from a different model family. Overall verdict: **accept**. H5.1 and H5.2 are correct
as written. H5.3–4a is correct, with minor expository gaps. Together they give the new conditional bound
**d = 2 ⇒ |P| ≥ 32768** for a minimum witness in the non-escaping branch.
There is no disproof and no witness.

## 1. Mechanical screen

| item | result |
|---|---|
| Candidate `.g` files | none were submitted (the report states this), so the evaluator had nothing to run |
| `check.g` rerun (`referee/rerun_check.out`) | reproduces `check.out` exactly at orders 16–64, 256 and 512. At order 128 the CPU cap was reached at 93 parents instead of 97. No assertion failures |
| `cd.g` rerun | matches `cd.out` up to the CPU cap (64: 81 vs 85 groups). No failures |
| `local.g` rerun | identical to `local.out` (orders 64–512) |
| `ranks.g` rerun | identical to `ranks.out`, including the H5.4a axes check |

### Independent referee tests (`referee/`)
* `ref_cd.g` → `ref_cd.out`: on 345 nonabelian groups of orders 32–256 (all of order 32 and 64, plus samples of
  orders 128 and 256), every check passed:
  - the CD basics, including K_X = Z(H_X);
  - **P3**: every g ∉ H_X fixes a subgroup of index ≥ 4 in an abelian K_X (226 elements). This is the lemma behind
    H5.7.
  - **P4**: localization (bounded-exponent maximizers lie in H_X and contain K_X) whenever K_X is elementary
    (922 maximizers);
  - the index-2 replacement H_X∩Y = H_Y, K_Y = K_X W, [H_X:H_Y] = [K_Y:K_X] ≤ 2 (248 sections), with C(X) = C(Y)
    when the codimension is ≥ 2;
  - the index-4 (plane) replacement (45 sections), and no line-projecting CD member when every coset moves W with
    codimension ≥ 2.

  There were 0 failures.
* `ref_mark.g` and `ref_mark2.g` used the author's selection rules, rewritten independently: MN = P, U,W ≤ D and
  C_P(N) = Z(N), with no requirement that M ≅ N. The test covered 2,894 markings at orders 64, 128 and 256 and
  checked the following:
  - R = U∩W, B(G_v) = W^v, and that the pairwise intersections of the W^v equal R;
  - d_v ≤ r ≤ d_1+d_2;
  - the H5.1 inequalities for e = 1, 2 (about 610,000 subgroup occurrences);
  - the G_v→N replacement (164 directions with d_v ≥ 1);
  - at r = 2, d = 1, s = 2 (4 markings of order 256): the P→N replacement of H5.6 and the M→D replacement of H5.5
    using S.

  There were 0 failures.
* Coverage caveat: no small marking has d = 2. The whole d = 2 branch (H5.2–H5.4a) therefore rests on the written
  proofs, which I checked line by line (below). The local sections in `local.g` test only the single-kernel
  inequalities.

## 2. Line-by-line check

**H5.1: accept.**
* R = U∩W follows from R ≤ D (round 6) and from the fact that U∩W is centralized by MN = P.
* B(G_v) = C_W(v) because Z(G_v) ≤ C_P(N) = Z(N).
* W^{v₁}∩W^{v₂} is centralized by G_{v₁}G_{v₂} = P, so it equals R. This gives d ≤ r ≤ 2d.
* The two replacement inequalities are correct:
  - For A ≤ G_v not in N, A∩W ≤ W^v.
  - For A ≤ M projecting onto V, A together with N generates P, so A∩W ≤ R.
* Descent is valid with different rules for the kernels and the overgroups. It needs only that one subgroup
  J ≤ D is preserved by all kernel isomorphisms and all overgroup isomorphisms.
* d ≥ 2 forces A(G_v) = A(N) and rules out line-projecting maximizers in M. If every maximizer of M lies in D, then
  A(M) = A(N) by counting, which gives descent. Otherwise a plane maximizer gives r ≤ 2. Hence the branches are
  r ∈ {1,2} with d = 1, or d = r = 2. The equality case under d = r = 2 also holds.

**H5.2: accept (one implicit sentence).**
* Component counts and |L(X)| are isomorphism invariants.
* With d = 2, no exterior vertex of M is adjacent to a vertex in D, because every exterior vertex projects onto the
  plane. So #comp(M) > #comp(D).
* In N, an exterior vertex A with C = A∩D has two possibilities:
  - C lies in a D-vertex, and then A is adjacent to that vertex;
  - C is inclusion-maximal, because any extension already has order a(D) = a(N). Then C contains B(D), and an
    element over t²D centralizes B(D).
* If t² moved B(D), every N-component would contain a D-vertex, so #comp(N) ≤ #comp(D). That contradicts
  #comp(N) = #comp(M).
* The step "B(D) ≤ L(N)" needs one sentence in the adjacent case: A·B(D) is elementary abelian because t²
  centralizes B(D), so maximality gives B(D) ≤ A.
* The bound |L(D):B(D)| ≥ 4 is correct: L(M)W ≤ L(D) with L(M)∩W = R, and |L(M)| = |L(N)| ≥ |B(D)|.

**H5.3–4a: minor (correct; small expository gaps).**
I verified each of the following:
* G_v→N replacement: cost 2 against gain ≥ 4. This gives C(G_v) = C(N) exactly, and m(M) = m(D) = m(N) with no
  line coordinates.
* The case H_M ≤ D gives C(M) = C(D) = C(N), and then descent by K_D.
* Replacing (H_M,K_M) forces H_M∩D = H_D, K_D = K_M W, and all indices equal to 4.
* ℧₁(K_D) = ℧₁(K_M) = ℧₁(K_N) = ℧₁(K_{G_v}) gives descent, so K_D is elementary.
* The cyclic projection is excluded: K_N∩S = W and K_D = K_N S, while t² centralizes S (H5.2), so an element of
  H_N over t²D centralizes K_D, which contradicts C_N(K_D) = H_D.
* C_D(L) = K_N follows from the strict measure inequality.
* The plane H_N/H_D is elementary, because ker(g−1) = ker(g−1)² forces g−1 = 0.
* The direct decomposition is P/H_N ≅ N/H_N × V, since H_M∩H_N = H_D.
* The commutator identities hold, using [W,v] ≤ R.

H5.4:
* Localization is a correct strict-measure argument; I tested it independently as P4.
* The rank-one exclusion for H_N is correct. Line maximizers are adjacent to the H_D graph. A plane maximizer
  meets K_D in exactly K_N, and it is adjacent to the line maximizer A_y·C_{K_D}(y). Hence #comp(N) ≤ #comp(D), a
  contradiction.
* Gap (minor): the constant-rank-two property of the H_M plane is asserted ("in particular"), not argued. It does
  follow at once from d = r = 2: C_{K_D}(h) = K_M·C_W(h) = K_M R = K_M.
* The images of the two planes lie in I. The injectivity of g ↦ (g−1)u is correct.
* The bound |P| ≥ 2^{dim R+11} is correct.

H5.4a:
* The unique second maximizer A_X is correct, by the involution criterion in the coset aT.
* The forced swap T ↔ A_X is correct, by comparing |Φ(M/T)| = |Φ(D/T)| with |Φ(N/T)|.
* [D:T] > 2 is correct (D/K_M would be elementary while N/T has a C₄ quotient).
* dim R > 2 is correct: H_M' = [A_M,W] ≤ R has rank ≥ 2 and is mapped to H_N' ≤ I∩Z(N) ≤ R. If dim R = 2,
  descent by the derived subgroup of the greatest CD member applies.
* The arithmetic 16·4·2⁹ = 16·2·4·2⁸ = 2¹⁵ is correct.

Conclusion: **d = 2 ⇒ |P| ≥ 32768** for a minimum non-escaping witness. This is new relative to CONTEXT.md, which
leaves this branch open.

**H5.5–6: minor.**
* m(M) = m(D) = m(N) = m(G_v) holds when s ≥ 2. I tested this on the 4 markings with r = 2, d = 1, s = 2.
* The identities for q and b are correct, as are K elementary by ℧₁ descent and the descent at q = b = 1.
* q = 4 ⇒ s = 2 is correct.
* Bullet 1 is correct (plane, and t² trivial on S). Bullet 2 is correct (t² moves S).
* The full-cyclic subcase gives a genuine smaller witness P₀ = H_M H_N, with overgroups H_{G_v} = H_N⟨h⟩.
  Therefore H_D = D in a minimum witness.
* H5.6 checks out step by step:
  - m(P) = m(N), since the P→N costs are 2 and 4 against gains 2 and 4;
  - b = 2;
  - H_{G_v} ≤ H_P forces the full plane as image;
  - the alternative H_P ≤ N collapses to q = b = 1;
  - if H_P maps onto P/M, then H_P is itself a witness.
* Hence H_P = P or H_P ≤ K = MΦ(P). The final remark that all maximizers are "even" means that they lie in K,
  through localization with K_P ≤ K_N elementary. That wording should be clarified.
* This result is a structural reduction, not an exclusion.

**H5.7: accept (correct but weak).**
* δ_i is a homomorphism on abelian K_N with kernel K_{G_i} and image [W,h_i] ≤ R.
* v ↦ z_v is an injective homomorphism V → R, because d = 1 means every direction moves W. So the z_i span a
  plane. "Faithfulness" is the wrong word, but the argument is right.
* The product operator is 1 + z₁(λ₁+λ₃) + z₂(λ₂+λ₃).
* The case analysis is complete:
  - all λ_i equal;
  - exactly two equal, which gives rank 1 and is excluded by P3;
  - all three distinct, which forces independence since an odd relation fails on W.
* This yields only a dichotomy, not a contradiction, and b = 1 is untouched.

**H5.tests: accept.** I reproduced the tests. As the author says, the small markings never reach d = 2, and none
of the tests impose M ≅ N.

**H5.gap: accept (honest).** The gap is correctly identified. An exterior maximizer can meet D in a subgroup that
is maximal by inclusion but not of maximum order, so the global descent does not close.

## 3. Assessment
The new information is a reduction of the c2 open non-escaping branch:
* r ≤ 2;
* d = 2 forces |P| ≥ 32768;
* r = 2, d = 1 forces H_P ∈ {P} or H_P ≤ MΦ(P), with H_D = D in the full-cyclic subcase;
* r = d = 1 gives a weak dichotomy.

Nothing here is a global obstruction or a construction. The branches d = 1 (r = 1, 2) remain open. For the YES
side, the result implies that a witness with every elementary centre in D at order 4096, 8192 or 16384 must have
d = 1.
