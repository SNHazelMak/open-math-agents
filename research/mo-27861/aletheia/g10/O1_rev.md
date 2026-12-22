# O1 (reviser): Fitting-quotient rigidity along automorphism cycles

Revision of `O1_gen.md` after `O1_ver1.md` (verdict: fixable). The cycle theorem (A)–(D) is unchanged in substance. Three repairs: Lemma 1(2) no longer imports the prime-by-prime sentence, which is false for radical equality alone (A4, Q8); the minimal-solution argument propagates a perfect radical-free factor to the minimum-order member; the identity factor is excluded, and “known cycle” / “non-nilpotent top” are not used for what was actually checked or proved.

Notation. For a finite group X: Z(X) is the centre, F(X) the Fitting subgroup, O_p(X) the largest normal
p-subgroup, R(X) the soluble radical, X^∞ the soluble residual (last term of the derived series),
Inn X ≅ X/Z(X) the inner automorphisms, Out X = Aut X / Inn X. A **cycle** is a sequence of finite groups
G_0, G_1, …, with G_{i+1} = Aut(G_i) and G_n ≅ G_0 for some n ≥ 1 (n = 1 covers fixed points G ≅ Aut G).
Indices are read mod n. Write Z_i = Z(G_i), F_i = F(G_i), R_i = R(G_i), I_i = Inn(G_i) ⊴ G_{i+1}.
These are necessary conditions on a cycle. They do not assert that a cycle of period n ≥ 2 exists.

## Claim

**Theorem.** Let (G_i) be a cycle. For every i:

**(A) Fitting rigidity.** G_{i+1} = I_i · F(G_{i+1}). Consequently
- G_{i+1}/F_{i+1} ≅ G_i/F_i (canonically, via G_i → I_i), so the Fitting quotient P := G_i/F_i is an invariant of the cycle. P may itself be nilpotent (for S3 it is C2). If one member is soluble then every member is, and the Fitting height is constant along the cycle;
- **Out(G_i) ≅ F_{i+1} / (F_i/Z_i) is nilpotent**, where F_i/Z_i is identified with F(I_i) ≤ F_{i+1};
- for every prime p, Out(G_i)_p ≅ O_p(G_{i+1}) / (O_p(G_i)Z_i/Z_i), the denominator being read in I_i, so
  |O_p(G_{i+1})| = |O_p(G_i)| · |Out G_i|_p / |Z_i|_p, and ∏_i |Out G_i|_p = ∏_i |Z_i|_p.
  This prime-by-prime formula uses Fitting equality. It is not a consequence of radical equality.

**(B) Radical rigidity.** G_{i+1} = I_i · R_{i+1}, Q := G_i/R_i is an invariant of the cycle (so the multiset
of nonabelian composition factors of G_i is that of Q, the same for all i), every automorphism of G_i induces an
**inner** automorphism of G_i/R_i, and the kernel C_{Aut G_i}(G_i/R_i) of Aut G_i → Aut(G_i/R_i) equals
R(Aut G_i). In particular it is soluble. Radical equality implies that Out G_i is soluble; it does not imply
the prime-by-prime formula of (A).

**(C) Perfect core.** G_i^∞ ∩ Z(G_i) = 1 and G_{i+1}^∞ ≅ G_i^∞.

**(D) Direct factors with trivial soluble radical.** Suppose G_i = D × H with D ≠ 1 and R(D) = 1. Then D is
complete, and no nontrivial radical-free group occurs twice as a direct factor of G_i (in particular G_i has
no direct factor isomorphic to D × D). If R(G_i) = 1, then G_i itself is complete, so G_i ≅ Aut G_i. If D is
also perfect (for instance D nonabelian simple: completeness then forces Out D = 1), then
G_{i+j} ≅ D × Aut^j(H) for all j ≥ 0, Aut^n(H) ≅ H, and Aut(H) ≇ H whenever Aut(G_i) ≇ G_i.

**Corollary (minimal solutions).** Let G be a solution of the Lean target (Aut G ≇ G, Aut^n G ≅ G, n ≥ 2) of
minimal order. Every member G_i of its cycle is again a solution and satisfies (A)–(C). In particular
R(G_i) ≠ 1, Out(G_i) is nilpotent, Aut G_i = Inn G_i · F(Aut G_i), and G_i^∞ ∩ Z(G_i) = 1. No G_i has a
nontrivial perfect direct factor with trivial soluble radical; in particular no G_i has a nonabelian simple
direct factor. Every **nontrivial** direct factor of G_i with trivial soluble radical is complete, has
nontrivial abelianisation, and occurs at most once.

(A), (B) and (C) are **local** tests: they need only G and Aut G. The condition "|Aut G / F(Aut G)| = |G/F(G)|"
alone already implies that Out G is nilpotent. The analogous radical equality implies that Out G is soluble,
and nothing about Sylow subgroups of Out G.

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
  (X/N)^∞ = X^∞N/N, because derived series pass to quotients. For finite X, X is soluble if and only if X^∞ = 1.
- (S4) Inn G ⊴ Aut G, with α c_g α^{-1} = c_{α(g)}. If Z(Y) = 1, then C_{Aut Y}(Inn Y) = 1, since an α commuting
  with every c_y has c_{α(y)} = c_y, so α(y)y^{-1} ∈ Z(Y) = 1. Inner automorphisms leave every normal subgroup
  invariant. If R(Y) = 1, then Z(Y) = 1. If X ≅ Y then Aut X ≅ Aut Y.
- (S5) Remak–Krull–Schmidt (Robinson, *A Course in the Theory of Groups*, 3.3.8): the indecomposable direct
  factors of a finite group are unique up to isomorphism and multiplicity. Hence D × H ≅ D × H' implies H ≅ H'.
- (S6) Bidwell–Curran–McCaughan (*Automorphisms of direct products of finite groups*, Arch. Math. 86 (2006)
  481–489, main theorem): if H and K have no common nontrivial direct factor, then
  |Aut(H×K)| = |Aut H|·|Aut K|·|Hom(H, Z(K))|·|Hom(K, Z(H))|. Not required for (D); an elementary substitute is given there.
- (S7) Radicals of direct products: R(D × H) = R(D) × R(H). The projections of R(D×H) are soluble normal
  subgroups, and R(D) × R(H) is soluble and normal.

### Lemma 1 (one step, for any finite G; no cycle assumed)

Let A = Aut G and I = Inn G. Then:
1. IF(A)/F(A) ≅ G/F(G) is a normal subgroup of A/F(A) whose quotient is a quotient of Out G. Hence |G/F(G)|
   divides |A/F(A)|, and equality holds iff A = I·F(A). In that case Out G ≅ F(A)/F(I) is nilpotent, and
   Out(G)_p ≅ O_p(A)/O_p(I) with O_p(I) ≅ O_p(G)Z(G)/Z(G).
2. IR(A)/R(A) ≅ G/R(G) is a normal subgroup of A/R(A) whose quotient is a quotient of Out G. Hence |G/R(G)|
   divides |A/R(A)|, and equality holds iff A = I·R(A). In that case Out G ≅ R(A)/R(I) is soluble.
   Radical equality does **not** imply Out(G)_p ≅ O_p(A)/O_p(I), nor the order formula
   |O_p(A)| = |O_p(I)| · |Out G|_p.
3. I^∞ ≤ A^∞ and |I^∞| = |G^∞| / |G^∞ ∩ Z(G)|. If Out G is soluble, then A^∞ = I^∞.

*Proof.* (1) By (S1), I ∩ F(A) = F(I). By (S2) and I ≅ G/Z(G), F(I) corresponds to F(G)/Z(G). So
IF(A)/F(A) ≅ I/(I ∩ F(A)) = I/F(I) ≅ G/F(G). It is normal because I and F(A) are normal. The quotient
A/IF(A) is a quotient of A/I = Out G. If the orders agree, then IF(A) = A, and
Out G = IF(A)/I ≅ F(A)/(F(A) ∩ I) = F(A)/F(I), a quotient of a nilpotent group, hence nilpotent.
A nilpotent group is the direct product of its Sylow subgroups, and F(I) = ∏ O_p(I), so the Sylow
p-subgroup of the quotient is O_p(A)/O_p(I). Here O_p(I) = O_p(A) ∩ I: the forward inclusion holds because
O_p(I) is characteristic in I ⊴ A, hence normal in A, and is a p-group; the reverse holds because
O_p(A) ∩ I is a normal p-subgroup of I. O_p(I) corresponds to O_p(G)Z(G)/Z(G) by (S2).
(2) The same identities with R in place of F, stopping before the Sylow sentence. At equality,
Out G ≅ R(A)/R(I) is a quotient of a soluble group, hence soluble. A soluble group need not be the direct
product of its Sylow subgroups, so the last sentence of (1) does not transfer.
Counterexamples (orders recomputed in `O1_rev_check4.out`): for G = A4 one has A ≅ S4, both radical
quotients trivial, Out of order 2 and soluble, and A = I·R(A), but |O_2(A) : O_2(A) ∩ I| ≠ |Out|_2.
For G = Q8 one has A ≅ S4, both groups soluble, Out of order 6 and soluble, and A = I·R(A), but the same
index differs from |Out|_3 at p = 3. (3) I^∞ is perfect, so I^∞ ≤ A^∞ by (S3). By (S3) with N = Z(G),
I^∞ corresponds to G^∞Z/Z ≅ G^∞/(G^∞ ∩ Z). If A/I is soluble, then (A/I)^∞ = 1, so A^∞ ≤ I. Being perfect,
A^∞ ≤ I^∞ by (S3). ∎

### Proof of (A)

By Lemma 1(1), |G_i/F_i| divides |G_{i+1}/F_{i+1}| for every i. Hence
|G_0/F_0| ≤ |G_1/F_1| ≤ … ≤ |G_n/F_n| = |G_0/F_0|, the last step because G_n ≅ G_0. All these are equalities,
so G_{i+1} = I_i F_{i+1} for every i and G_{i+1}/F_{i+1} ≅ G_i/F_i. The nilpotency of Out and the p-part
formula follow from Lemma 1(1), not from Lemma 1(2). Taking orders,
|O_p(G_{i+1})| = |Out G_i|_p · |O_p(G_i)| / |Z_i|_p, because
|O_p(I_i)| = |O_p(G_i)Z_i/Z_i| = |O_p(G_i)| / |Z_i|_p. The product of these ratios around the cycle is 1,
which gives the product formula. Solubility of G_i is equivalent to solubility of P = G_i/F_i, which is
invariant, so either every member is soluble or none is. For soluble X ≠ 1, the Fitting height satisfies
h(X) = 1 + h(X/F(X)), and h(1) = 0, so h(G_{i+1}) = h(G_i). ∎

### Proof of (B)

Since F_{i+1} ≤ R_{i+1}, (A) gives G_{i+1} = I_i R_{i+1}. Lemma 1(2) then gives G_{i+1}/R_{i+1} ≅ G_i/R_i = Q,
and Out G_i soluble. Any soluble normal subgroup of Q lifts to a soluble normal subgroup of G_i containing
R_i, so R(Q) = 1 and Z(Q) = 1.
R_i is characteristic, so restriction gives θ: A := Aut G_i → Aut(Q), with θ(I_i) = Inn Q.
The image θ(R(A)) is soluble, and normal in θ(A) because R(A) ⊴ A. Also Inn Q ⊴ Aut Q, so Inn Q ⊴ θ(A).
Their intersection N = θ(R(A)) ∩ Inn Q is therefore normal in Inn Q. Under Inn Q ≅ Q it corresponds to a
soluble normal subgroup of Q, hence N = 1. Both factors are normal in θ(A), so
[θ(R(A)), Inn Q] ≤ N = 1. Thus θ(R(A)) centralises Inn Q, and (S4) gives θ(R(A)) = 1.
Hence θ(A) = θ(I_i)θ(R(A)) = Inn Q: every automorphism induces an inner automorphism of Q.
Equivalently, [R(A), I_i] ≤ R(A) ∩ I_i = R(I_i) by (S1), so R(A) already acts trivially on
I_i/R(I_i) ≅ Q. Finally R(A) ≤ ker θ and |A : ker θ| = |Inn Q| = |Q| = |A/R(A)|, so ker θ = R(A).
The nonabelian composition factors of G_i are those of G_i/R_i = Q, since R_i is soluble. ∎

### Proof of (C)

Out G_i is soluble by (A) (nilpotent, in fact). Lemma 1(3) gives G_{i+1}^∞ = I_i^∞, so
|G_{i+1}^∞| = |G_i^∞| / |G_i^∞ ∩ Z_i| ≤ |G_i^∞|. Around the cycle all these are equalities, so
G_i^∞ ∩ Z_i = 1. Then I_i^∞ ≅ G_i^∞/(G_i^∞ ∩ Z_i) = G_i^∞. ∎

### Proof of (D)

Let G := G_i = D × H with R(D) = 1. By (S7), R(G) = 1 × R(H) and Q = G/R(G) = D × H̄ with H̄ = H/R(H).
R(H̄) = 1, so Z(H̄) = 1.

*D is complete.* Z(D) ≤ R(D) = 1. Take α ∈ Aut D. Then α × id ∈ Aut G induces (α, id) on Q. By (B), this
equals conjugation by some (d, h̄). On H̄, c_{h̄} = id, so h̄ ∈ Z(H̄) = 1. On D, α = c_d. Thus Out D = 1,
and D is complete. In particular, if H = 1 then R(G) = 1 forces G complete, so G ≅ Aut G.

*Each radical-free isomorphism type occurs once.* Suppose G = D_1 × D_2 × H' with an isomorphism φ: D_1 → D_2
and D_1 ≠ 1, R(D_1) = 1. The automorphism (x, y, h) ↦ (φ^{-1}y, φx, h) induces on Q = D_1 × D_2 × H̄' an
automorphism carrying the normal subgroup D_1 × 1 × 1 to 1 × D_2 × 1 ≠ D_1 × 1 × 1. By (S4) this
automorphism is not inner, which contradicts (B). Thus no nontrivial radical-free isomorphism type occurs twice as a direct factor; in particular G has no direct factor isomorphic to D × D.

*Stripping a perfect D.* H is characteristic in G. Indeed, by (B) every automorphism of G induces an inner
automorphism of Q, and inner automorphisms preserve the normal subgroup 1 × H̄. The preimage of 1 × H̄ under
G → Q is H, because ker(G → Q) = {1} × R(H) ≤ H. The centraliser of a characteristic subgroup is
characteristic, and C_G(H) = D × Z(H). Since D is perfect and Z(H) is abelian,
C_G(H)' = D' × Z(H)' = D, which is therefore characteristic in G. Restriction gives an injective
homomorphism Aut G → Aut D × Aut H. Componentwise action embeds Aut D × Aut H into Aut G and splits that
restriction, so Aut G = Aut D × Aut H. Completeness gives Aut D ≅ D, hence Aut G ≅ D × Aut H.
(The same equality of orders follows from (S6): Hom(D, Z(H)) = 1 because D is perfect and Z(H) is abelian,
Hom(H, Z(D)) = 1 because Z(D) = 1, and a common nontrivial direct factor E would satisfy R(E) = 1 and would
occur twice, which the previous paragraph forbids.)

Now G_{i+1} is a cycle member isomorphic to D × Aut H. Applying the same argument to that member and
inducting on j gives G_{i+j} ≅ D × Aut^j(H) for all j ≥ 0. With j = n,
D × Aut^n H ≅ G_{i+n} ≅ G_i = D × H, so Aut^n H ≅ H by (S5). If Aut H ≅ H, then
G_{i+1} ≅ D × H ≅ G_i. For a nonabelian simple D: R(D) = 1 and D is perfect, so the first paragraph forces
Out D = 1.

*Corollary.* The isomorphism type is periodic: G_n ≅ G_0 implies G_{n+1} = Aut(G_n) ≅ Aut(G_0) = G_1, and
inductively G_{i+n} ≅ G_i. Thus Aut^n(G_i) ≅ G_i for every i. Suppose G_i ≅ G_{i+1} for some i. Then
G_{i+1} ≅ Aut(G_{i+1}), and inductively G_j ≅ G_i for all j ≥ i. Choose k with kn ≥ i. Then
G_0 ≅ G_{kn} ≅ G_i ≅ G_{i+1} ≅ Aut(G_i) ≅ Aut(G_0) = G_1, contradicting Aut G_0 ≇ G_0. So every member is
a solution, and (A)–(C) hold for all members. By (D) with H = 1, R(G_i) = 1 would make G_i complete, hence
G_i ≅ Aut G_i, which is impossible. Thus R(G_i) ≠ 1.

Suppose some member G_i = D × H has D ≠ 1 perfect and R(D) = 1. Every member is a solution, so
Aut(G_i) ≇ G_i. Part (D) gives G_{i+j} ≅ D × Aut^j(H) for all j ≥ 0, Aut^n(H) ≅ H, and Aut(H) ≇ H.
Choose k with kn ≥ i and set j = kn − i. Then G_{i+j} ≅ G_0 and G_{i+j} ≅ D × K with K = Aut^j(H), so
G_0 ≅ D × K and |K| = |G_0|/|D| < |G_0|. The tower of H satisfies Aut^{n+t}(H) ≅ Aut^t(H) for all t ≥ 0.
It is not a fixed point at any level: if Aut^{m+1}(H) ≅ Aut^m(H), then Aut^{m+t}(H) ≅ Aut^m(H) for all
t ≥ 0. Choose t_0 ≥ 0 with t_0 ≡ −m (mod n) and t_1 ≥ 0 with t_1 ≡ 1−m (mod n). Periodicity gives
Aut^{m+t_0}(H) ≅ H and Aut^{m+t_1}(H) ≅ Aut(H), so H ≅ Aut(H), a contradiction. Therefore Aut(K) ≇ K.
Also Aut^n(K) = Aut^{j+n}(H) ≅ Aut^j(H) = K. So K is a solution of order strictly less than |G_0|,
contradicting minimality. Hence no member has a nontrivial perfect direct factor with trivial soluble
radical. A nonabelian simple direct factor is perfect and radical-free, so none occurs.
A nontrivial direct factor E of G_i with R(E) = 1 is complete and occurs at most once, by (D). It is not
perfect, so E/E' ≠ 1. The identity subgroup is a direct factor with trivial radical and trivial
abelianisation, which is why the last sentence is restricted to nontrivial factors. ∎

## Computational checks (GAP 4.16.1, re-run for this revision)

Scripts `O1_rev_check1.g`–`O1_rev_check4.g`, outputs `O1_rev_check1.out`–`O1_rev_check4.out`. Checks 1–3 are
the generator scripts with output paths redirected; check 3's comment now says radical-index equality, not
"Out soluble". Results of checks 1–3 match the generator outputs.

- **`O1_rev_check1.out`.** The listed fixed points, not a census of every cycle: all 16 listed SmallGroup
  fixed points ((8,3), (12,4), (40,12), (48,48), (84,7), (108,26), (220,7), (240,189), (312,45), (432,533),
  (640,21536), (864,4661), and the complete groups (24,12), (42,1), (120,34), (168,43)), plus S7×C2.
  Each satisfies G ≅ Aut G and passes T1 (|A/F(A)| = |G/F(G)|), Out nilpotent as Aut/Inn, T2 (G^∞ ∩ Z = 1),
  T3 (radical-index equality, and each generator of Aut G induces an inner automorphism of G/R(G)) and T4
  (|Out| = |Z|). Negative control: S6×C2 is not a fixed point (|Out| = 4) and fails T1, T3 and T4, although
  Out is nilpotent. So T1 is strictly stronger than "Out nilpotent".
- **`O1_rev_check2.out`.** Lemma 1 on arbitrary towers: every SmallGroup of order 2..40, depth 4, |Aut| ≤ 50000.
  That is 605 steps G → Aut G with **0 violations** of the divisibilities |G/F(G)| ∣ |A/F(A)|,
  |G/R(G)| ∣ |A/R(A)| and |G^∞|/|G^∞∩Z| ∣ |A^∞|. In all 460 equality steps, Out was nilpotent and
  Inn·F(A) = A. There were 145 strict-increase steps; each certifies that its source is on no cycle.
- **`O1_rev_check3.out`.** Pruning on `search/edges_le511.txt` (4,099 nodes; independently, 4,099 edges, of
  which 606 have target also a node):
  - T1 passes for 2,105 nodes, T2 for 4,080, radical-index equality for 4,063, and T1 ∧ T2 for 2,095.
    T1 alone removes 1,994/4,099 = 48.6% of the nodes. Radical-index equality is what is counted; it implies
    Out soluble, but the converse is false.
  - All 10 fixed points in the file pass.
  - Of the 606 nodes whose Aut is again a node, **196 survive the two-step test**. 10 of these are fixed points.
- **`O1_rev_check4.out`.** Sharpness of the Lemma 1(2) repair, recomputed directly:
  - A4: |G/R| = |A/R| = 1, Out soluble of order 2, Inn·R(A) = A, but the p-core index differs from |Out|_p at p = 2. Fitting equality fails (3 vs 6).
  - Q8: both groups soluble, Out soluble of order 6, Inn·R(A) = A, but the p-core index differs at p = 3. Fitting equality fails (1 vs 6).
  - S6×C2: Out soluble of order 4, while |G/R| = 720 and |A/R| = 1440. Radical-index equality is strictly stronger than solubility of Out.
  - S3: |G/F| = |A/F| = 2, so the Fitting quotient has order 2 and is nilpotent. This is why (A) says "Fitting quotient", not "non-nilpotent top".
  - D8: Fitting equality holds and no p-core mismatch occurs, so the prime-by-prime formula of (A) is not vacuous.

## Relevance

1. **Sharper bookkeeping than in the brief.** Out(G_i) soluble is replaced by **nilpotent**, and the multiset
   identity ∏|Out|_p = ∏|Z|_p is refined, at Fitting level only, to
   |O_p(G_{i+1})| = |O_p(G_i)|·|Out G_i|_p/|Z_i|_p. The Fitting quotient P = G/F(G) is frozen along a cycle;
   it need not be non-nilpotent. All motion takes place inside the Fitting subgroups, and every outer class
   has a representative in F(Aut G). The search can be organised by the invariant P.
2. **Local, monotone obstruction.** |G_k/F(G_k)| and |G_k/R(G_k)| are non-decreasing along every
   automorphism tower, and a cycle needs them constant. A single strict increase certifies that the start
   is on no cycle. T1 prunes about half of the Aut-graph nodes in one step and leaves 196 of 606 after two
   steps (`O1_rev_check3.out`).
3. **Rules out several near-miss families from the Evolve rounds**, without further computation:
   - quasisimple-by-central constructions (3.A6∘C27, 2.A7∘C4, SL(2,5)×…), where G^∞ meets Z (C);
   - simple direct factors with Out ≠ 1 (PSL(2,8), A5, A6, …) and repeated radical-free factors (D);
   - members whose outer automorphism group is non-nilpotent (A), such as a subgroup isomorphic to S3 ≅ GL(2,2).

   A minimal solution has nontrivial soluble radical and no perfect direct factor with trivial soluble
   radical, which makes the B2 "simple factors only change the twist" observation rigorous for a minimal
   witness. Any remaining insoluble top Q must be realised so that all automorphisms act on Q as inner
   automorphisms.

Status: **proved** (Lemma 1(2) weakened to the statement (B) uses; minimality transfer made explicit; GAP checks re-run, 0 violations of the corrected statements).
