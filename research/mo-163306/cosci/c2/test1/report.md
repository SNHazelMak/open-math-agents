# c2 / test1 — H3: square-root branching above nonidentity targets (disproof direction)

Work dir: `research/mo-163306/cosci/c2/test1/`. All GAP runs from `research/mo-163306` via `run.ps1` (timeout 840 s,
internal CPU cap 780 s). Notation as in aletheia/CONTEXT.md: Case 2, D = M∩N, P/D = C4×V (V = C2²), coordinates
(a,l); N = (*,0)D, M = (0,*)D, K = (2C4×V)D, G_v = (*,L_v)D (see PROVED below).

Files: `rootlib.g` (RtSig = the H3 signature, identical to gen1/roots.g Root1; RtTree = full canonical squaring tree
with class-size labels; Faithful; CaseTwo), `d1.g` (controls), `s1lib.g`/`s1_w*.g` (TRIPLE set), `s2lib.g`/`s2_w*.g`
(PAIR set).

## Status log

### PROVED (elementary, complete proofs)
Coordinates: P/D = N/D × M/D = C4 × V, N = (*,0)D, M = (0,*)D, K = (2C4×V)D, G_v = (*,L_v)D, L_v = {0,l_v}.
Since P/D is abelian of type C4×C2², (a,l)² = (2a,0) mod D.

**R1 (leaf decomposition / coset localisation).** For every v the squaring digraph x→x² of G_v is the squaring
digraph of N with |N| new leaves attached: no element of G_v∖N is a square in G_v (G_v/N has exponent 2), and every
x ∈ G_v∖N has x² ∈ N∩K. More precisely, writing ρ_c(z) = #{x ∈ cD : x² = z} for c ∈ P/D:
- z ∈ N∖K (cosets (±1,0)D) has no square root anywhere in P;
- z ∈ C := (2,0)D: r_N(z) = ρ_(1,0)+ρ_(3,0), r_M(z) = 0, r_{G_v}(z) = r_N(z) + ρ_(1,l_v)+ρ_(3,l_v); every root lies outside K;
- z ∈ D: r_N(z) = ρ_(0,0)+ρ_(2,0), r_M(z) = ρ_(0,0)+Σ_v ρ_(0,l_v), r_{G_v}(z) = r_N(z)+ρ_(0,l_v)+ρ_(2,l_v); every root lies in K.
Hence Σ_v r_{G_v}(z) = r_P(z) + 2 r_N(z) pointwise (R2), and the exterior roots of D-targets coming from M∖D are
exactly the ρ_(0,l_v) parts. (Proof: read off from (a,l)² = (2a,0).)

**R3 (the H3 signature is class-level data).** RtSig(X) (= gen1/roots.g Root1) and even the full canonical squaring
tree RtTree(X) with class-size labels are functions of Γ(X) = (conjugacy classes, their sizes, element orders, the
2-power map on classes). Proof: for a class Z, every z ∈ Z has r(z) = Σ_{C : C^[2] = Z} |C|/|Z|, and the roots of z
in a class C number |C|/|Z|, each with the same record (|C|, r(C)); conjugation is an automorphism of the labelled
squaring graph, so subtrees of conjugate vertices are isomorphic. GAP check (d2.g): RtSig computed from Γ alone
agrees with the element-level RtSig on all 564 groups visited (all of orders 16, 32, 64 and every 10th of order 128),
0 mismatches. Consequence: H3 can never separate groups with isomorphic Γ (same class sizes, orders and squaring of
classes) — it is coarser than "character table + power maps", and **in particular strictly coarser than EvInv on the
B control** (G1, G3 of cand_stem have equal RtSig but different centres |Z| = 16 vs 8; d2.out).

**R4 (G-side vacuity under a cycling automorphism).** If some τ ∈ Aut(P) normalises N and permutes the three G_v
cyclically, then RtSig(G_1) = RtSig(G_2) = RtSig(G_3) (indeed G_1 ≅ G_2 ≅ G_3) for trivial reasons, so every G-side
H3 constraint is empty, and the H3 conjecture for such P is *equivalent* to RtSig(M) ≠ RtSig(N). The A controls
(F1/F2 "moved A4" family, aletheia/r8_yes/build.g: τ = conjugation by the A4 element t of order 3, which fixes D and
N) are exactly such P and satisfy every eligibility hypothesis (faithful action, C_P(N) = Z(N), N nonabelian, equal
G^ab) — d1.out. So the G-side half of H3 carries **no** information in the families that currently reach G-match 1.0;
any H3 contradiction must come from the M-vs-N comparison alone there.

### COMPUTED (controls, d1.g / d2.g; 3 markings)
| control | |P| | RtSig M=N | RtTree M=N | #G RtSig types | EvInv fails (M vs N) | M≅N |
|---|---|---|---|---|---|---|
| A1 cand_128_1621 | 2048 | no | no | 1 | 4,9,10,14 (class 4 vs 5, Frattini, UCS, class/order stats); involutions 64 vs 80 | no |
| A2 cand_256_53064 | 4096 | no | no | 1 | 4,9,10,14; involution counts equal (160) | no |
| B cand_stem | 4096 | yes | yes | 2 (G2 odd; G1,G3 RtSig-equal but EvInv-different) | – | yes (explicit iso) |

Exact diagnosis. A: G_v isomorphic by τ; M has class 4 with upper central series [1024,128,16,4,1] vs N class 5
[1024,256,64,32,4,1] (A2). The RtSig difference sits at the central involution: in A2 both have 160 roots of the
central involution but the second-level root records differ (M: roots in classes of size 2/4/8 with 0 or 32 roots;
N: different mix), plus 4-element targets of class size 2,4 vs 4,8 (d2.out). B: G2 has 320 involutions vs 192, the
G_v differ in Z (C2^4, C2^4, C2^3) and in |℧_1(G_v')| = [2,1,2]; G1 vs G3 differ only in Z and class
statistics (not in RtSig).

### COMPUTED (exhaustive / sampled scans)
**S2 — direct test of the H3 conjecture at order 256 (complete over the PAIR list).** search/out/pair_8_w*.txt lists
the 3,200 groups of order 256 having some C4-kernel isomorphic to some C2²-kernel. All 3,200 visited (s2_w0..2.out).
Eligible Case-2 markings (M ≅ N by IdGroup, Index(P, M∩N) = 16, N nonabelian, C_P(N) = Z(N), equal G^ab): **1,084**;
all 1,084 have faithful P/N-action on N^ab (consistent with the already-proved faithfulness condition in CONTEXT.md). Among them: three G_v RtSig-equal: **0**; RtTree-equal: 0; EvInv-equal: 0;
at least two G_v isomorphic: 684. So the H3 conjecture holds on every eligible marking of order 256, but RtSig never
separated a triple that EvInv failed to separate (both counts are 0).

**S1 — M-vs-N side when the G_v are already isomorphic (order 256).** search/out/triple_8_w0.txt lists the 1,013 groups
of order 256 having an N whose three overgroups are pairwise isomorphic. For each such N and each Case-2 C4-kernel M:
compare M with N. All 1,013 groups visited (workers 0, 1: s1_w0/1.out; worker 2 rerun with progress output:
s1r_w2.out, since the first run hit the wall-clock timeout before printing): **16,984** such N, **553,648** Case-2
markings (**9,268** eligible); RtSig(M) = RtSig(N) in **0**, RtTree 0, EvInv(M) = EvInv(N) in 0. So at order 256,
whenever the three G_v are isomorphic, M and N are already separated by the H3 signature (and by EvInv).

**S3 — F1/F2 moved-A4 family at |P| = 4096 (G_v isomorphic via τ).** The 24 rows of aletheia/r8_yes/postall.out with
equal M/N element-order profiles (SHAPE flag 2, D ∈ {SG(256,53064), SG(256,53091)}): all eligible (faithful,
C_P(N) = Z(N)), G RtSig types 1 in all 24, RtSig(M) ≠ RtSig(N) and RtTree(M) ≠ RtTree(N) in all 24; EvInv fails on
{4,9,10,14} (8 rows), {3,4,9,10,14} (11) or {3,4,9,10,13,14} (5) — i.e. the lower central series always differs too.

**S4 — evolve 95.71 near-misses (M ≅ N exactly).** g9_A1 (|P| = 1024): EvInv-matched M at N#140, G EvInv types 2,
G RtSig types 3 (involutions 48/96/48). g10_B2 (|P| = 4096): 16 EvInv-matched (N, M), involution counts equal
[80,80,80], yet G EvInv types 2 and G RtSig types 2 (the odd G is detected by RtSig without help from Ω₁).

**S5 — order-512 sample of the S1 test (s5_w0..2.out).** Random sample (seed 163306) of 3,000 of the 9,873 order-512
TRIPLE ids (triple512_sample.txt), split over 3 workers with a 700 s CPU cap. Visited 300 + 113 + 282 = **695** groups
(worker 0 was stopped by the wall-clock timeout; its last PROGRESS line is used). Case-2 markings with three
isomorphic G_v: 108,340 + 197,732 + 146,700 = **452,772**, eligible 3,192 + 1,732 + 4,148 = **9,072**. RtSig(M) =
RtSig(N): **0**; EvInv(M) = EvInv(N): **0**; RtTree equalities 0 (workers 1, 2).

**S6 — absolute separating power (s6.out).** On all groups of order 64 (267) and 128 (2,328): EvInv has 218 / 1,361
classes, RtSig 258 / 2,118, jointly 262 / 2,174. So as an *abstract* invariant RtSig is far finer than the evaluator
(e.g. SG(128,946), SG(128,962), SG(128,963) are EvInv-equal but RtSig-distinct). Yet in the Case-2 setting (S1, S2)
it never separated a single pair or triple that EvInv had left unseparated. Interpretation: the obstruction in the
eligible Case-2 configurations is "coarse" (lower central series / Ω₁ / abelianisation-level), not a fine
square-root branching phenomenon; the H3 invariant gives no extra leverage exactly where it is needed.

### CONJECTURED
**C1 (H3 first lemma, invariant level).** In Case 2 with N nonabelian, M ≅ N (or merely RtSig(M) = RtSig(N)),
C_P(N) = Z(N) and equal G_v^ab, the four signatures RtSig(N)=RtSig(M), RtSig(G_1), RtSig(G_2), RtSig(G_3) can never
all coincide. Status: no counterexample in S1 (order 256, M-vs-N side), S2 (order 256, all 1,084 eligible M ≅ N
markings), S3 (24 F-family markings, |P| = 4096), S4 and the order-512 sample S5. Not proved. C1 implies the "no"
answer to MO-163306 (a witness would make all four signatures equal), but it is strictly STRONGER than it: by R3
it would also exclude every Γ-equal non-isomorphic configuration, so C1 could be false even if the answer is "no".

### DEAD_END (precise failure record for H3 as a global disproof)
1. **No mechanism.** R1/R2 give exact root-count identities (Σ_v r_{G_v} = r_P + 2r_N; r_M on D-targets =
   ρ_00 + Σ_l ρ_(0,l)), but every identity is linear in the unknown coset counts ρ_c(z) and has solutions compatible
   with all four signatures coinciding; summing over the 4 complements of N/D (when τ exists) gives
   Σ_φ r_{M_φ} = 2r_P + 4ρ_00 − 2r_N on D, again no parity/size contradiction. The descent "from maximal-order roots"
   requires matching targets in N∖D with targets in D under an abstract isomorphism M ≅ N, but RtSig records only the
   *abstract* labelled tree, which forgets the D-vs-C location (the isomorphism need not respect D), so the descent
   cannot even be started without the marked subgroup — exactly the "intrinsic recovery of H_v/D" problem refuted in
   earlier rounds.
2. **Coarseness (R3).** RtSig is determined by Γ, hence by the character table with power maps. A disproof via any
   Γ-level invariant would have to show that no Γ-equal (Brauer-pair-like) but non-isomorphic configuration can occur,
   which is a stronger and different statement from what the problem needs.
3. **G-side vacuity (R4).** In the only families reaching G-match 1.0 (moved A4, τ of order 3) the G-side condition is
   automatic, and there H3 reduces to "RtSig(M) ≠ RtSig(N)", which in every computed case is already implied by a
   lower-central-series difference (class(M) ≠ class(N)), i.e. by EvInv components 4/9/10/14.
4. **No extra separation.** In S1/S2/S3 RtSig separated exactly the markings EvInv separated; on B it is strictly
   weaker than EvInv (R3). Its extra abstract resolving power (S6) is never used.
5. **Hybrid A×B constructions** (fibre product over a common quotient) would have order ≥ 2048·4096/16 > 2^14, beyond
   the evaluator limit; none was built, so no candidate .g file was produced or scored in this run.

### WITNESS
None. No candidate group was constructed in this run (hence nothing to score with evolve/evaluate.ps1).

## Conclusion
H3 does not yield a global disproof. Its signature is class-level data (R3); under a G-cycling automorphism its
G-side is vacuous (R4); and in every scan (order 256 complete: S1 553,648 markings and S2 1,084 eligible M ≅ N
markings; order-512 sample S5: 452,772 markings; |P| = 4096 F-family S3) it separated exactly what EvInv separated,
never more. Conjecture C1 survives every test but has no proof mechanism. The data point instead to "coarse"
obstructions: lower central series, Ω₁ and centre. A future disproof should target class(M) vs class(N) in the
cycling-automorphism case (in A1/A2 class(M) = 4 < 5 = class(N), and all 24 S3 rows fail on the lower-central-series components of EvInv) rather than square-root branching.
No witness was found and no candidate was built, so nothing was scored. Total GAP visits in this run were about 8,100 groups (S1 1,013; S2 3,200; S5 695; S6 2,595; d2 564; plus
the controls).

