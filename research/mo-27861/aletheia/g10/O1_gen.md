# O1 (generator, obstruct): Fitting-quotient rigidity along automorphism cycles

Notation. For a finite group X: Z(X) is the centre, F(X) the Fitting subgroup, O_p(X) the largest normal
p-subgroup, R(X) the soluble radical, X^∞ the soluble residual (last term of the derived series),
Inn X ≅ X/Z(X) the inner automorphisms, Out X = Aut X / Inn X. A **cycle** is a sequence of finite groups
G_0, G_1, …, with G_{i+1} = Aut(G_i) and G_n ≅ G_0 for some n ≥ 1 (n = 1 covers fixed points G ≅ Aut G).
Indices are read mod n. Write Z_i = Z(G_i), F_i = F(G_i), R_i = R(G_i), I_i = Inn(G_i) ⊴ G_{i+1}.

## Claim

**Theorem.** Let (G_i) be a cycle. For every i:

**(A) Fitting rigidity.** G_{i+1} = I_i · F(G_{i+1}). Consequently
- G_{i+1}/F_{i+1} ≅ G_i/F_i (canonically, via G_i → I_i), so P := G_i/F_i is an invariant of the cycle and,
  for soluble members, the Fitting height is constant along the cycle;
- **Out(G_i) ≅ F_{i+1} / (F_i/Z_i) is nilpotent**;
- for every prime p, Out(G_i)_p ≅ O_p(G_{i+1}) / (O_p(G_i)Z_i/Z_i), so
  |O_p(G_{i+1})| = |O_p(G_i)| · |Out G_i|_p / |Z_i|_p, and ∏_i |Out G_i|_p = ∏_i |Z_i|_p.

**(B) Radical rigidity.** G_{i+1} = I_i · R_{i+1}, Q := G_i/R_i is an invariant of the cycle (so the multiset
of nonabelian composition factors of G_i is that of Q, the same for all i), every automorphism of G_i induces an
**inner** automorphism of G_i/R_i, and the kernel C_{Aut G_i}(G_i/R_i) of Aut G_i → Aut(G_i/R_i) equals
R(Aut G_i). In particular it is soluble.

**(C) Perfect core.** G_i^∞ ∩ Z(G_i) = 1 and G_{i+1}^∞ ≅ G_i^∞.

**(D) Direct factors with trivial soluble radical.** Suppose G_i = D × H with D ≠ 1 and R(D) = 1. Then D is
complete, and G_i has no direct factor isomorphic to D × D. If D is also perfect (for instance D nonabelian
simple, in which case Out D = 1 is forced), then G_{i+j} ≅ D × Aut^j(H) for all j ≥ 0, Aut^n(H) ≅ H, and
Aut(H) ≇ H whenever Aut(G_i) ≇ G_i.

**Corollary (minimal solutions).** Let G be a solution of the Lean target (Aut G ≇ G, Aut^n G ≅ G, n ≥ 2) of
minimal order. Every member G_i of its cycle is again a solution and satisfies (A)–(C). In particular, Out(G_i)
is nilpotent, Aut G_i = Inn G_i · F(Aut G_i), and G_i^∞ ∩ Z(G_i) = 1. No G_i has a nontrivial perfect direct
factor with trivial soluble radical; in particular no G_i has a nonabelian simple direct factor. Every direct
factor of G_i with trivial soluble radical is complete, has nontrivial abelianisation, and occurs at most once.

(A), (B) and (C) are **local** tests: they need only G and Aut G. The condition "|Aut G / F(Aut G)| = |G/F(G)|"
alone already implies that Out G is nilpotent.

## Proof

### Standard facts used

- (S1) If N ⊴ X, then F(N) = N ∩ F(X) and R(N) = N ∩ R(X). *Proof.* F(N) is characteristic in N, so it is
  normal in X. It is nilpotent, so F(N) ≤ F(X), and hence F(N) ≤ N ∩ F(X). Conversely, N ∩ F(X) is a nilpotent
  normal subgroup of N, so N ∩ F(X) ≤ F(N). The same argument works for "soluble" in place of "nilpotent".
- (S2) If Z ≤ Z(G), then F(G/Z) = F(G)/Z, R(G/Z) = R(G)/Z, and O_p(G/Z) = O_p(G)Z/Z.
  *Proof.* Z is a nilpotent normal subgroup, so Z ≤ F(G) ≤ R(G), and F(G)/Z ≤ F(G/Z). Conversely, if N/Z = F(G/Z)
  has class c, then γ_{c+1}(N) ≤ Z ≤ Z(N), so γ_{c+2}(N) = 1. Thus N is nilpotent and N ≤ F(G). The radical
  case follows because extensions of soluble groups by soluble groups are soluble. For O_p: F(G) = ∏_q O_q(G),
  so F(G/Z) = ∏_q O_q(G)Z/Z, and O_q(G)Z/Z ≅ O_q(G)/(O_q(G) ∩ Z) is a normal q-subgroup. The Sylow p-subgroup
  of the nilpotent group F(G/Z) is therefore O_p(G)Z/Z, and that Sylow p-subgroup is O_p(G/Z).
- (S3) X^∞ is the largest perfect subgroup of X: a perfect P ≤ X satisfies P = P^{(k)} ≤ X^{(k)} for all k. Also
  (X/N)^∞ = X^∞N/N, because derived series pass to quotients.
- (S4) Inn G ⊴ Aut G, with α c_g α^{-1} = c_{α(g)}. If Z(Y) = 1, then C_{Aut Y}(Inn Y) = 1, since an α commuting
  with every c_y has c_{α(y)} = c_y, so α(y)y^{-1} ∈ Z(Y) = 1. Inner automorphisms leave every normal subgroup
  invariant. If R(Y) = 1, then Z(Y) = 1.
- (S5) Remak–Krull–Schmidt (Robinson, *A Course in the Theory of Groups*, 3.3.8): the indecomposable direct
  factors of a finite group are unique up to isomorphism and multiplicity. Hence D × H ≅ D × H' implies H ≅ H'.
- (S6) Bidwell–Curran–McCaughan (*Automorphisms of direct products of finite groups*, Arch. Math. 86 (2006)
  481–489, main theorem): if H and K have no common nontrivial direct factor, then
  |Aut(H×K)| = |Aut H|·|Aut K|·|Hom(H, Z(K))|·|Hom(K, Z(H))|.
- (S7) Radicals of direct products: R(D × H) = R(D) × R(H). The projections of R(D×H) are soluble normal
  subgroups, and R(D) × R(H) is soluble and normal.

### Lemma 1 (one step, for any finite G; no cycle assumed)

Let A = Aut G and I = Inn G. Then:
1. IF(A)/F(A) ≅ G/F(G) is a normal subgroup of A/F(A) whose quotient is a quotient of Out G. Hence |G/F(G)|
   divides |A/F(A)|, and equality holds iff A = I·F(A). In that case Out G ≅ F(A)/F(I) is nilpotent, and
   Out(G)_p ≅ O_p(A)/O_p(I) with O_p(I) ≅ O_p(G)Z(G)/Z(G).
2. The same holds with R in place of F, and "soluble" in place of "nilpotent".
3. I^∞ ≤ A^∞ and |I^∞| = |G^∞| / |G^∞ ∩ Z(G)|. If Out G is soluble, then A^∞ = I^∞.

*Proof.* (1) By (S1), I ∩ F(A) = F(I). By (S2) and I ≅ G/Z(G), F(I) corresponds to F(G)/Z(G). So
IF(A)/F(A) ≅ I/(I ∩ F(A)) = I/F(I) ≅ G/F(G). It is normal because I and F(A) are normal. The quotient
A/IF(A) is a quotient of A/I = Out G. If the orders agree, then IF(A) = A, and
Out G = IF(A)/I ≅ F(A)/(F(A) ∩ I) = F(A)/F(I), a quotient of a nilpotent group. A nilpotent group is the
direct product of its O_p's, and F(I) = ∏ O_p(I), so the Sylow p-subgroup of the quotient is O_p(A)/O_p(I).
O_p(I) is described by (S2). (2) is identical, using the radical parts of (S1) and (S2). (3) I^∞ is perfect, so
I^∞ ≤ A^∞ by (S3). By (S3) with N = Z(G), I^∞ corresponds to G^∞Z/Z ≅ G^∞/(G^∞ ∩ Z). If A/I is soluble, then
A^∞ ≤ I. Being perfect, A^∞ ≤ I^∞ by (S3). ∎

### Proof of (A)

By Lemma 1(1), |G_i/F_i| divides |G_{i+1}/F_{i+1}| for every i. Hence
|G_0/F_0| ≤ |G_1/F_1| ≤ … ≤ |G_n/F_n| = |G_0/F_0|, the last step because G_n ≅ G_0. All these are equalities,
so G_{i+1} = I_i F_{i+1} for every i and G_{i+1}/F_{i+1} ≅ G_i/F_i. The nilpotency of Out and the p-part
formula follow from Lemma 1(1). Taking orders, |O_p(G_{i+1})| = |Out G_i|_p · |O_p(G_i)| / |Z_i|_p; the product
of these ratios around the cycle is 1, which gives the product formula. For soluble X ≠ 1, the Fitting height
satisfies h(X) = 1 + h(X/F(X)), so h(G_{i+1}) = h(G_i). ∎

### Proof of (B)

Since F_{i+1} ≤ R_{i+1}, (A) gives G_{i+1} = I_i R_{i+1}. Lemma 1(2) then gives G_{i+1}/R_{i+1} ≅ G_i/R_i = Q.
R_i is characteristic, so restriction gives θ: A := Aut G_i → Aut(Q), with θ(I_i) = Inn Q. The image θ(R(A))
is a soluble normal subgroup of θ(A) ⊇ Inn Q, so θ(R(A)) ∩ Inn Q is a soluble normal subgroup of Inn Q ≅ Q
(R(Q) = 1 gives Z(Q) = 1). Because R(Q) = 1, this intersection is trivial. Then [θ(R(A)), Inn Q] = 1, and
(S4) gives θ(R(A)) = 1. Hence θ(A) = θ(I_i)θ(R(A)) = Inn Q: every automorphism induces an inner
automorphism of Q. Finally, R(A) ≤ ker θ and |A : ker θ| = |Inn Q| = |Q| = |A/R(A)|, so ker θ = R(A). The
nonabelian composition factors of G_i are those of G_i/R_i = Q, since R_i is soluble. ∎

### Proof of (C)

Out G_i is soluble by (A). Lemma 1(3) gives G_{i+1}^∞ = I_i^∞, so
|G_{i+1}^∞| = |G_i^∞| / |G_i^∞ ∩ Z_i| ≤ |G_i^∞|. Around the cycle all these are equalities, so
G_i^∞ ∩ Z_i = 1. Then I_i^∞ ≅ G_i^∞/(G_i^∞ ∩ Z_i) = G_i^∞. ∎

### Proof of (D)

Let G := G_i = D × H with R(D) = 1. By (S7), R(G) = 1 × R(H) and Q = G/R(G) = D × H̄ with H̄ = H/R(H).
R(H̄) = 1, so Z(H̄) = 1.

*D is complete.* Z(D) ≤ R(D) = 1. Take α ∈ Aut D. Then α × id ∈ Aut G induces (α, id) on Q. By (B), this
equals conjugation by some (d, h̄). On H̄, c_{h̄} = id, so h̄ ∈ Z(H̄) = 1. On D, α = c_d. Thus Out D = 1.

*No D × D factor.* Suppose G = D_1 × D_2 × H' with an isomorphism φ: D_1 → D_2. The automorphism
(x, y, h) ↦ (φ^{-1}y, φx, h) induces on Q = D_1 × D_2 × H̄' an automorphism carrying the normal subgroup
D_1 × 1 × 1 to 1 × D_2 × 1 ≠ D_1 × 1 × 1. By (S4) this automorphism is not inner, which contradicts (B).

*Stripping a perfect D.* D and H have no common nontrivial direct factor E. Otherwise D = E × D' and
H = E × H', so R(E) ≤ R(D) = 1 by (S7), and G would have the direct factor E × E, which is excluded by the
previous paragraph applied to E. Also Hom(H, Z(D)) = 1 since Z(D) = 1, and Hom(D, Z(H)) = 1 since D is perfect
and Z(H) is abelian. By (S6), |Aut G| = |Aut D||Aut H|. Since Aut D × Aut H embeds in Aut G, it follows that
Aut G = Aut D × Aut H ≅ D × Aut H, because D is complete.

Now G_{i+1} is a cycle member with the direct factor D. Applying the same argument to G_{i+1} = D × Aut H
(with R(D) = 1 and D perfect) and inducting on j gives G_{i+j} ≅ D × Aut^j(H) for all j ≥ 0. With j = n,
D × Aut^n H ≅ G_{i+n} ≅ G_i = D × H, so Aut^n H ≅ H by (S5). If Aut H ≅ H, then
G_{i+1} ≅ D × H ≅ G_i. For a nonabelian simple D: R(D) = 1, D is perfect, and completeness means Out D = 1.

*Corollary.* Let G_0 be a solution and suppose G_i ≅ G_{i+1} for some i. Then G_j ≅ G_i for all j ≥ i. Since
G_0 ≅ G_{kn} for every k, choosing kn ≥ i gives G_0 ≅ G_1, a contradiction. So every member is a solution, and
(A)–(C) hold for all members. If a member G_i = D × H had D ≠ 1 perfect with R(D) = 1, then (D) would make
H a solution of order |G_i|/|D| < |G_i|. Applying the same argument to the minimal-order member gives a
contradiction. ∎

## Computational checks (GAP 4.16.1, all run; scripts and outputs in this folder)

- **`O1_check1.g` → `O1_check1.out`.** Every known cycle, i.e. every fixed point: all 10 fixed points with
  nontrivial centre and order ≤ 511 ((8,3), (12,4), (40,12), (48,48), (84,7), (108,26), (220,7), (240,189),
  (312,45), (432,533)), plus (640,21536), (864,4661), S7×C2 and the complete groups (24,12), (42,1), (120,34) and
  (168,43). Each one is confirmed to satisfy G ≅ Aut G and passes every test: T1 (|A/F(A)| = |G/F(G)|), Out
  nilpotent computed directly as Aut/Inn, T2 (G^∞ ∩ Z = 1), T3 (|A/R(A)| = |G/R(G)|, with each generator of
  Aut G checked by `IsInnerAutomorphism` to induce an inner automorphism of G/R(G)) and T4 (|Out| = |Z|).
  Negative control: S6×C2 is not a fixed point (|Out| = 4) and fails T1 and T3, although its Out C2² *is*
  nilpotent. So T1 is strictly stronger than "Out nilpotent".
- **`O1_check2.g` → `O1_check2.out`.** Lemma 1 on arbitrary towers: all towers starting at every SmallGroup of
  order 2..40, depth 4, with |Aut| ≤ 50000. That is 605 steps G → Aut G with **0 violations** of the
  divisibilities |G/F(G)| ∣ |A/F(A)|, |G/R(G)| ∣ |A/R(A)| and |G^∞|/|G^∞∩Z| ∣ |A^∞|. In all 460 equality
  steps, Out was nilpotent and Inn·F(A) = A, as Lemma 1 predicts. There were 145 strict-increase steps;
  **each one certifies that its source group is on no cycle**.
- **`O1_check3.g` → `O1_check3.out`.** Pruning power on the certified Aut-graph data `search/edges_le511.txt`
  (4,099 nodes: non-cyclic, Z ≠ 1, order ≤ 511, Aut identified):
  - T1 passes for 2,105 nodes, T2 for 4,080, the radical test for 4,063, and T1 ∧ T2 for 2,095. So **the
    local test T1 alone removes 48.6% of the nodes**.
  - All 10 fixed points pass.
  - Of the 606 nodes whose Aut is again a node, only **196 survive the two-step test**, i.e. G and Aut G both
    pass. 10 of these are fixed points.

## Relevance

1. **Sharper bookkeeping than in the brief.** Out(G_i) soluble is replaced by **nilpotent**, and the multiset
   identity ∏|Out|_p = ∏|Z|_p is refined to the level of Fitting subgroups:
   |O_p(G_{i+1})| = |O_p(G_i)|·|Out G_i|_p/|Z_i|_p. The whole non-nilpotent top P = G/F(G) is *frozen* along a
   cycle; all motion takes place inside the Fitting subgroups, and every outer automorphism class has a
   representative in F(Aut G). The search can therefore be organised by the invariant P: a cycle is a periodic
   orbit of "Fitting extensions of a fixed P".
2. **Local, monotone obstruction.** |G_k/F(G_k)| and |G_k/R(G_k)| are non-decreasing along *every*
   automorphism tower, and a cycle needs them constant. A single strict increase anywhere in a tower certifies
   that the start (and every earlier level) is on no cycle. This cheap filter prunes about half of the
   Aut-graph nodes in one step and leaves 196 of 606 after two steps (`O1_check3.out`).
3. **Rules out several near-miss families from the Evolve rounds.** These cases are excluded without further
   computation:
   - quasisimple-by-central constructions (3.A6∘C27, 2.A7∘C4, SL(2,5)×…), where G^∞ meets Z (C);
   - simple direct factors with Out ≠ 1 (PSL(2,8), A5, A6, …) and repeated factors D × D (D);
   - members whose outer automorphism group involves GL-type non-nilpotent actions (A), such as S3 ≅ GL(2,2).

   By the Corollary, a minimal solution has no perfect direct factor with trivial soluble radical, which makes
   the B2 "simple factors only change the twist" observation rigorous. Any remaining insoluble top Q must be
   realised so that *all* automorphisms act on Q as inner automorphisms.

Status: **proved** (complete proof above; GAP checks consistent, 0 violations).
