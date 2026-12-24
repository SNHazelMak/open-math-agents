# L7 hints (Phase 2, round L7, REVISER cycles; 2026-12-23)

State: Skeleton.lean has **11 sorries = 11 open maths leaves** (Lean debt 0). L5 and L6 closed about 75 sub-cells but **no whole leaf**, so the flat counter is 2/5, and the phase stops at 5/5. A leaf counts only when ALL of its residual cells are closed. L7 is a REVISER round. Do NOT start from scratch:
1. Read your leaf's L6 draft(s) and review(s): lean/L6/<leaf>_draft.md and _review.md, plus the _b versions if they exist. Read CASETREE.md "## L6 results".
2. Apply every correction the reviews demand (the "repair" sentences) and keep every ACCEPTED closure.
3. Close the remaining residual cells. Write ONE self-contained consolidated document that proves the WHOLE leaf, citing accepted earlier work by file and section. If you cannot close every cell, close as many as possible and finish with an explicit list of the exact residual cells.
Tools: (T1) descent to P/J for characteristic J computed identically in M, N and the G_i; (T2) Lemma C: equal exterior-involution counts on the three lines, and inv(P) ≡ inv(N) mod 3; (T3) the cyclic-top obstruction; (T4) order bounds, |P| ≥ 8192 overall. Lemma X (xcut, accepted): a faithful action of a 2-group Q on an abelian 2-group V, in which every involution has fixed index ≥ 4, satisfies exp(Q)² ≤ 2[V:C_V(Q)]. Screen every new lemma in GAP (C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime). The do-not-cite list is in aletheia/CONTEXT.md.
BOTH DIRECTIONS: if a residual cell looks consistent, write its exact witness constraints.

## leaf_O4_strictEven_partialLarge [math]
Only ONE cell is left: iii-nc (S/U noncyclic). The §5a claims (an odd element of order four in N, and K(N)=KΦ(N')) are unproved; either prove them or avoid them. Lemma X may bound exp(S/U).
- leaf_O4_strictEven_partialLarge (accept): residual = iii-nc: S/U noncyclic (unchanged). The §9 rows are only unverified necessary conditions; the §5a-derived conditions (odd element of order four in N, K(N)=KΦ(N')) still need proof

## leaf_O4_equalMixed [math]
EM-ext-res is CLOSED (L6/_b). The only open rows are the kernel cells EM-ker-conf and EM-ker-mov, split as Equal-line, Equal-plane and Double (L6 _b draft). Apply the review's repair (|Γ_N|=|Γ_M|) and use Lemma X: exp(L/X)² ≤ 2[B:IU].
- leaf_O4_equalMixed_b (minor): residual = EM-ker-conf: Equal-line; EM-ker-conf: Equal-plane; EM-ker-conf: Double; EM-ker-mov: Equal-line; EM-ker-mov: Equal-plane; EM-ker-mov: Double
- leaf_O4_equalMixed (no_proof): residual = EM-ext-res FULL; EM-ext-res PARTIAL; EM-ker-conf FULL; EM-ker-conf PARTIAL; EM-ker-mov FULL; EM-ker-mov PARTIAL

## leaf_O4_strictEven_partialOne [math]
Cyclic Q is closed in all three a=1 rows. Residual: the Q-noncyclic versions of aOne_alpha_eps0, aOne_alpha_eps1 and aOne_beta, where every φ-stable cyclic subgroup containing ξ has order ≤ 4; plus aLarge_Q_noncyclic. Lemma X and an exponent-4 argument are the natural next step.
- leaf_O4_strictEven_partialOne (accept): residual = aOne_alpha_eps0_Qnoncyclic; aOne_alpha_eps1_Qnoncyclic; aOne_beta_Qnoncyclic

## leaf_O6_plane_s1_strict [math]
Use the SHARPER residual rows from L6 _b (accepted): S2-full (j=2, n=1, I=U, 8≤k≤a); S2-partial (j=2, n≥2, U≤I, 1≤k≤a); S4b-full (j=4, n=1, I=R, 16≤k≤a, V_M<T0); S4b-partial (j=4, n≥2, U∩I=R, 2≤k≤a). k=4 and k=8 were killed by explicit arguments, so generalise them as an induction on k.
- leaf_O6_plane_s1_strict_b (accept): residual = S2-full: j=2, n=1, I=U, 8<=k<=a; S2-partial: j=2, n>=2, U<=I, 1<=k<=a; S4b-full: j=4, n=1, I=R, 16<=k<=a, V_M<T0; S4b-partial: j=4, n>=2, U∩I=R, 2<=k<=a
- leaf_O6_plane_s1_strict (no_proof): residual = S2-full; S4b-full; S2-partial.Ptop; S2-partial.Pstrict; S4b-partial.Ptop; S4b-partial.Pstrict

## leaf_O2 [math]
- leaf_O2_b (major): residual = 20 (γ) cells with d²∉Φ(B_i)G_i', rank≥3, incomparable Frattini subgroups, no proved T≤A*; stated d²∈Φ(B_i)K_iG_i' and [B_i:Ψ_i]=4; R1.1, R1.2b, R1.3, R2.2, R2.3, R3.1, R3.2b, R3.3
- leaf_O2 (minor): residual = R1.2b: q=2, commuting, n=2, xi in Q0 [unverified refinement: E=<z,p>; §11 exterior contact or interior contact with j>2]; R1.3 with xi in Q0: q=2, commuting, n>=3 [unverified refinement: same contact alternatives with j>l]; R2.3 with l>=3: q=2, noncommuting, E=<z,p>, xA involution-free (verified in §8) [unverified refinement: §12 injection H/F->C/E]; R3.2b: q=4, n=2, xi in Q0 [unverified refinement: the three §10 contact alternatives]; R3.3 with xi in Q0: q=4, n>=3 [unverified refinement: the same three alternatives, only Case II with different colours if Q is non-elementary]

## leaf_O4_equalEven [math]
- leaf_O4_equalEven (accept): residual = EE1r (unchanged from L4d, plus section-1 tests); EE2s-fix: EE2s with t trivial on P_0; [X:E]>=64, some kernel map g with g(E)<=X, P_0,P_1<=H'∩J', s not in Y_N/X, |P|>=2^24; EE2s-move: EE2s with t moving P_0; as EE2s-fix plus shortest exit n>=5, [X:E]>=1024, |P|>=2^28; EE2t-fixLambda: EE2t with t trivial on Lambda; unique intermediate plane member Y/X with Y/X ⊕ F/X = H/X; EE2t-moveLambda: EE2t with t moving Lambda; unique intermediate H-side member, every kernel iso f has f(E)<=X (no one-step kernel exit), [X:E]>=64, no J-side plane member contains s; EE2l (unchanged); EE3s (unchanged); EE3l (unchanged)

## leaf_O4_strictEven_fullLarge [math]
- leaf_O4_strictEven_fullLarge_b (accept): residual = Row I: c=l+1, p=l, K_M=K_N=K_D!=1, all V_v^*<K_D, both parity characters on every line, (7b) fails; Row II: c=l, K_M=K_D, p in {c-1,c}, all V_v^*<K_D, parity characters, (7b) fails; Row III: c=l, K_M>K_D, A_l<=Y, p=c, K_M=K_N, K_D!=1, gamma_c(D) not<= V_v^*Y on every line, (7b) fails; Row IV: c=l, K_M>K_D, A_l not<=Y, p=c, no silent lift, (7); index-2 V forces equal a_v>1 and Z_{c-1}(M)<=D; if c=3 and K_D=1 also a=k>=32, m>=5, (11), (14), nontransport of R
- leaf_O4_strictEven_fullLarge (accept): residual = S_I^=: k ≥ 8, saturated, class(P) = c, ΓZ fails at every depth, all V_v equal; S_I^≠: k ≥ 8, saturated, class(P) = c, ΓZ fails at every depth, V_v pairwise distinct; S_II′: k ≥ 8, saturated, class(P) = c+1, ΓZ fails at every depth

## leaf_O4_strictMixed [math]
- leaf_O4_strictMixed (minor): residual = fullEight_(2,2)_split_b1_eq_c1_eq1_a8_z_eq_yp_or_yq; fullEight_(2,2)_split_b1_eq_c1_eq1_a8_z_notin_Y; fullEight_(2,2)_split_b1_eq_c1_eq1_a_gt_8

## leaf_O6_plane_s1_eq [math]
- leaf_O6_plane_s1_eq (minor): residual = E4b-2; E4c-nc; E2b-II-small; E2b-II-large; E2d-I; E2d-II

## leaf_O6_line_evenEven_s1_big [math]
- leaf_O6_line_evenEven_s1_big_b (major): residual = (see review)
- leaf_O6_line_evenEven_s1_big (minor): residual = imgMixed.extraMember with Y elementary, the §5 rank-increasing failure and the §6 J(beta_0)=0 constraint; imgEven.Sat* with |Y|>=8 and g(Y_0) not<= F+<a>; imgEven.nonSat with |Y|>=8; imgEven.nonSat |Y|=4, F* not<= T_N, one full line, dim F=4; imgEven.nonSat |Y|=4, two full lines, dim F=4; imgEven.nonSat |Y|=4, two full lines, dim F=3 (Cor 8 constraints: fbar(y)!=y)

## leaf_O7 [math]
- leaf_O7 (minor): residual = O7.I.low.A; O7.I.low.C; O7.I.in; O7.I.out; O7.IIa.large; O7.IIb-3
