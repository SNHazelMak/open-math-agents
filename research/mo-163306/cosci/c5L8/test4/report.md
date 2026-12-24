# c5L8 test4 — H3 "Central-character packet switching": report

Verdict: **no whole leaf closed (0/11)**. The H3 lemmas below are PROVED and checked in GAP, but they are
consequences of G1≅G2≅G3 alone and are blind to M≅N. The decisive "affine-fibre rigidity"
step is CONJECTURED/unsupported, and the strategy is recorded as a DEAD_END for leaf closure.
No witness was found.

## Setting
These are the (1,1) leaves: the O4 family, O6 and O7 (not O2, which is (2,1)).
- N ⊲ P with P/N ≅ C2², R = Ω1Z(P), W = Ω1Z(N) = R⟨w⟩ with w ∉ R.
- The exterior lifts x1, x2, x3 represent the three nonzero cosets of P/N, with G_i = N⟨x_i⟩.
- s11 means B(G_i) := (W ∩ Z(G_i)) = R for all i, i.e. W^{x_i} ≠ W pointwise.
- F_X(λ;t) = Σ_{χ∈Irr(X|λ)} t^{log2 χ(1)}, computed in GAP as the degree histogram of X/ker λ minus that of X/R.

## PROVED

**L0 (commutator map).** In the s11 setting, x ↦ [w,x] is a homomorphism P → R with kernel N.
Proof: [w,xy] = [w,y][w,x]^y, and [w,x] ∈ R ≤ Z(P) because w is central in N and P/N is elementary, so w^x ∈ W and w^x w^{-1} ∈ W.
Under s11, w^x ≠ w for every exterior x.
Hence z_i = [w,x_i] is independent of the lift, the map is injective on P/N, and {1,z1,z2,z3} = Z is a plane in R.

**L1 (Clifford switching identity).** For λ ∈ R^ and each i,
2·F_{G_i}(λ;t) = t·F_N(λ;t) + (4−t)·A_i(λ;t), where A_i(λ;t) counts the x_i-invariant θ ∈ Irr(N|λ) by degree.
Proof: G_i/N has order 2. Invariant θ extend in 2 ways, giving 2 characters of the same degree. Non-invariant θ pair up and induce to one character of degree 2θ(1). Equating the counts gives the identity.

**L2 (vanishing; corrects a sign in the H3 text).** A_i(λ) = 0 whenever λ(z_i) = −1.
Proof: θ^{x_i}(w) = θ(w^{x_i^{-1}}) = θ(w z_i^{±1}) = λ(z_i)θ(w), and θ(w) ≠ 0 because w is central in N.
The H3 text wrote "A_i = 0 when λ(z_i) = 1", which is the wrong sign.
Corollary: for λ ∉ Z^⊥, exactly two i have λ(z_i) = −1, so at most one direction can "switch". For those two directions, 2F_{G_i}(λ) = tF_N(λ) (the "baseline packet").

**L3 (packet transport).** Every isomorphism φ: G_i → G_j maps R to R and induces σ ∈ GL(R^) with F_{G_j}(λ∘φ^{-1}) = F_{G_i}(λ).
Proof: under s11, R = Ω1 Z(G_i) is characteristic. (Under s11, Ω1Z(G_i) = W ∩ Z(G_i) = R, given Ω1Z(G_i) ≤ Ω1Z(N)=W; that last inclusion needs Ω1Z(G_i) ≤ N. If it fails, R must be replaced by Ω1Z(G_i). The GAP code uses the intrinsic Ω1Z.)

**L4 (R = Z dichotomy; the H3 first lemma, with the sign fixed).** Suppose R = Z has rank 2 and G1≅G2≅G3. Let λ_i be the unique nonzero character with λ_i(z_i) = +1. Put B_i = tF_N(λ_i) and C_i = 2F_{G_i}(λ_i).
Then either C_i = B_i for all i (no switching), or B1 = B2 = B3 and C1 = C2 = C3.
Proof: by L2, the multiset of nonzero packets of 2F_{G_i} is {B_k : k ≠ i} ∪ {C_i}. By L3 these multisets are equal for all i, since the zero packet is fixed by σ and σ permutes nonzero points. Suppose C_1 ≠ B_1. Then {B2,B3,C1} = {B1,B3,C2} = {B1,B2,C3}.
- Remove B3 from the first two to get {B2,C1} = {B1,C2}. Since C1 ≠ B1, we get C1 = C2 and B2 = B1.
- Symmetrically, {B2,B3,C1} = {B1,B2,C3} gives B3 = B1 and C3 = C1.

**L5 (twisted-Brauer no-switch criterion).** For exterior x and λ ∈ R^,
#Irr_x(N|λ) = (1/|R|) Σ_{r∈R} λ(r) c_x(r), where c_x(r) = #{classes C of N : C^x = rC}.
Proof: Brauer's permutation lemma applied to the twisted action of ⟨x⟩ × R on classes and characters.
Hence A_i(λ)(1) = 0 for all λ ≠ 0 if and only if c_{x_i} is constant on R.

**L6 (fibre symmetry).** For λ ∉ Z^⊥, the two extensions μ± of λ to W^ satisfy F_N(μ+) = F_N(μ−). This holds because some x_i maps one fibre onto the other (L2).
On the M side (if M has the analogous U = R⟨u⟩ with y = [u,t] ≠ 1), t swaps the U^-fibres over λ with λ(y) = −1, and P fixes no character of M over such λ.

**L7 (Clifford over M ⊲ P with P/M ≅ C4).**
F_P = (t²/4)F_M + (4 − t²/4)a_1 + (t − t²/4)a_2, where a_1 counts P-invariant θ and a_2 counts θ with stabiliser of index 2.

## COMPUTED
(Library pk.g; surveys survey.g/search2.g; all runs used GAP 4.16.1 with timeout below 15 min.)

### C1. Clifford/vanishing/packet survey on Case-2 configurations with M≅N (survey.g)
| order | configs | R⊄N (skipped) | cliffBad | vanishBad | s11 | R=Z | packet-equiv G's | iso G's | packet-equiv but G's not iso | abelianizations equal, not iso | abelianizations equal, packets separate |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 64 (all) | 264 | 160 | 0 | 0 | 0 | 0 | 32 | 0 | 32 | 0 | 0 |
| 128 (all) | 3172 | 1764 | 0 | 0 | 0 | 0 | 424 (rel. 688) | 0 | 424 (rel. 688) | 244 | 4 |

- L1 and L2 hold in every tested case (cliffBad = vanishBad = 0).
- Packet equivalence is far weaker than isomorphism. Example: P = SG(64,61) with G's = SG(32,23), SG(32,22), SG(32,2) is packet-equivalent but non-isomorphic. Every such case at 128 comes from P = SG(128,165), with G ids [64,56],[64,193],[64,56].
- Packets and abelianization are incomparable. 244 triples have equal abelianizations but are not isomorphic. Packets separate only 4 of those 244, and the 32/424 packet-equivalent triples include cases with different abelianizations.

### C2. "Witness minus M≅N" search (search2.g)
For (P,N) with P/N ≅ C2² and the three G_i pairwise isomorphic (IdGroup), requiring R ≤ N and s11, then for every M with P/M ≅ C4 and MN = P:
| order | (P,N) pairs | G's iso | R≤N | s11 | rank R | R=Z (no-switch / switched-equal / L4 fails) | M configs | M≅N | M packet-equiv N |
|---|---|---|---|---|---|---|---|---|---|
| 64 (all) | 602 | 76 | 28 | 0 | – | 0 | 0 | 0 | 0 |
| 128 (all 2328) | 11471 | 1102 | 286 | 12 | 3 (all 12) | 0 | 96 | 0 | 0 |
| 256 (every 40th id, 1403 groups) | 7693 | 254 | 110 | 1 | 2 (1) | 1 / 0 / 0 | 4 | 0 | 0 |

- No witness was found, which is consistent with CONTEXT (no witness of order ≤ 512).
- In all 100 M-configurations, PacketEquiv(M,N) is already false. The packet test on (M,N) is not the binding obstruction at these orders, so no "packet-only survivor" was found.
- The single R=Z instance falls in the no-switching branch of L4, so L4 is consistent but vacuous there.

### C3. cand_10 (lean/L3/yes_leaf_O6/cand_10.g, |P| = 8192, evaluator score 91.43)
- R = Z has rank 2: z1 = f12, z2 = f13, z3 = f12·f13, and s11 holds.
- N-packets: F_N(λ1) = 32·t², while F_N(λ2) = F_N(λ3) = 8·t³.
- Exceptional packets: F_G1(λ1) = 32t² + 8t³, so A_1 = 16t². F_G2(λ2) = F_G3(λ3) = 16t³, so A = 8t³.
- Zero packets are all [64,176,16]. A_i = 0 wherever λ(z_i) = −1 (L2 confirmed).
- **L4 rejects the seed.** Switching occurs (C_i ≠ B_i), but B1 = 32t³ ≠ B2 = 8t⁴, so the switched-equal branch is impossible. Accordingly, relative packet matches are G1–G2: 0, G1–G3: 0, G2–G3: 2.
- PacketEquiv(M,N) = true. The packet test does not see cand_10's M≇N, so the residual defect (kernel involution counts) is invisible to packets.
- Evaluator on cand10_copy.g: 91.43 (Case 2, d = 5, MNmatch 0.93, Gmatch 0.88). The evaluator's own invariants already separate the G's, so packets add no new rejection power here.

## CONJECTURED (not established)
- **Affine-fibre rigidity (the H3 "open step").** For rank R ≥ 3, the GL(R^)-maps matching the packet arrays of G1, G2, G3 would either identify the two R-hyperplanes or preserve a common quotient kernel, which combined with M≅N gives a contradiction.
- No evidence supports this. In particular, the packet data is entirely a consequence of G_i ≅ G_j and the L1/L2 structure. Nothing in it refers to M, and R is not intrinsic to M or N, so there is no mechanism to bring M≅N in.

## DEAD_END (precise failure record)
1. **Packets cannot close any leaf on their own.**
   - Every packet constraint (L1–L4) is a necessary consequence of G1 ≅ G2 ≅ G3 together with the s11 structure.
   - Every leaf hypothesis class already assumes these.
   - A contradiction therefore needs an input from M ≅ N, and the packet language has no handle on M: R = Ω1Z(P) is not characteristic in M or N, and an isomorphism M → N need not carry R to R.
2. **L4 gives two consistent branches, not a contradiction.**
   - No switching means c_{x_i} is constant on R (L5). This is realised in the data: the order-256 R=Z instance.
   - Switched-equal (B1=B2=B3, C1=C2=C3) is not excluded by any accepted CASETREE fact. The order-256 slice contains no instance of it.
   - So the R=Z sub-case is not closed by L4.
3. **The invariant is weak.** Packet equivalence accepts 424 non-isomorphic G-triples at order 128, is incomparable with abelianization, and adds nothing beyond the evaluator on cand_10.
4. **Leaves closed: 0 of 11.** This covers O2, O4_equalEven, O4_equalMixed, O4_strictEven_fullLarge, O4_strictEven_partialOne, O4_strictEven_partialLarge, O4_strictMixed, O6_plane_s1_eq, O6_plane_s1_strict, O6_line_evenEven_s1_big and O7. No residual cell listed in CASETREE §L5–L7 is closed outright either: the residual cells are not expressed in terms of central-character packets, and L4 only applies when R = Z has rank 2.

## WITNESS
None. No M ≅ N configuration was found in the searches (orders 64 and 128 complete; order 256 a 1/40 slice). The candidate .g files cand10.g and cand10_copy.g are copies of the existing cand_10 (score 91.43), not new candidates.

## Files
- pk.g: the packet library (PacketFn, SwitchA, PacketMatches, IntrinsicPF, PacketEquiv).
- survey.g with run64.g/out and run128.g/out (C1).
- search2.g, survey_idx4.g, s2_64.g, s2_128.g/out and s2_256.g/out (C2).
- cand10.g and cand10_copy.g (C3).
