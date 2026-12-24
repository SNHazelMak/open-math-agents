# Review: leaf_O4_strictEven_fullLarge (L9 draft)

**Verdict: ACCEPT as a split (partial). The leaf is NOT closed.** All rows I, II, III, IVa and IVb from L7 stay open, so this round does not close a whole leaf. The draft says so itself ("Partial, not a whole-leaf proof"; §6 table).

## 1. Mechanical screen
- I reran `fullLarge_exchange.g` (output in `_results/rev_fullLarge_exchange.out`). There were no errors and no assertion failures.
  - exchange [6162,6202,2688,2688,96,0]
  - relative/label [0,0,0,538,5196,2328]
  - UT4 relative [64,16,16,4,8] and [4,2,2,1,2]
  - incidence [45,39,0]
  - label tests [36,0,24], [1452,96,72], [20412,672,10920]
  - single exchange [12032,6296,96,11936,6296,48128,6744]

  These counts differ from the draft's (6346/6386/2928, …) only because the runs hit CPU cutoffs at different points. The failure columns are zero in both, and the "relative sample empty" claim matches.
- Independent test `_results/rev_fullLarge_indep24.g` of (24) and (25) in full generality:
  - all groups of order 16–64, r = 2..class;
  - B any abelian normal subgroup, F_* = C_G(B);
  - every pair of index-2 subgroups that is jointly onto on F_*;
  - K_* the normal closure of γ_r(A1)γ_r(A2).

  Result: `indep24 [441984,18946,0,0]`, i.e. 18,946 nontrivial cases with 0 failures for (24) and 0 for (25).
- Independent test `_results/rev_fullLarge_D2.g` of the §3a lemma (every abelian normal subgroup centralizes D_2(A) when A is its own CD top). It runs over groups of order 16–64 plus a sample of order 128. D_2 is approximated by the commutators of elements with class size 2. Result: `[952 tops, 27124 pairs, 0 failures]`.

## 2. Step audit
- **(24).** G = F_*D_*. The relative upper series with respect to the normal subgroup D_* consists of normal subgroups. Escaping B contradicts L5 A0. Correct.
- **(25).** Dedekind law. Correct.
- **(25a) and its verbal form.** Φ is additive and depends only on the actions on B_*, through the choices n'_j ∈ N∩A and f ∈ F_* with fb ∈ A. Correct. The "in particular" statement needs N* ⊉ F, which β*(F) ≠ 0 supplies wherever it is used.
- **(26).** In I–II: K_D = K, A_v ≤ K_M, Y ≤ K_N. In III: K = K_DY, A_v ≤ Y. Λ_v = YA_v uses Δ_J^{c-1} = Δ_L^{c-1} for c ≥ 3. Correct.
- **§3 independence.** Liftable characters form a subgroup (the Bockstein is additive). Both α and β kill T ≤ D ≤ FJ. B_v − T generates B_v, and strict growth would contradict γ_c(G) ≤ K*. So B_v ≤ D*, X_v ≤ γ_c(D*) ≤ K* ≤ R and γ_c(G) = KK*. This gives (27), with q > 1 independent of the line, and (28). **Class c+1 is excluded in II and III.** Correct.
- **(29).** C_C(B_v) = C_1 follows from the strict CD estimate in both cases a > k and a = k. C_1 ≤ F, and C_G(u) = E since [u,t^2] = z^2 = 1. Correct.
- **§3a.**
  - The D_2 lemma: classes have size two, so d is central. C_A(x^b) = C_A(x), and the CD bound gives C_A(L_*) = ⟨x,Z(A)⟩, hence d^b = d.
  - J is its own CD top (m(J) = |J||Z(J)|), so D_2(J) ≤ C_1. W∩H = R.
  - Every bad map sends L_i into S, and f(S_*) = V_*.
  - The inverse of a bad map is bad. The bad-map graph is complete multipartite, hence connected.
  - The F_2^3 incidence argument is complete.

  **dim R = 3 with z ∉ Z is impossible in I–III.** Correct.
- **§3b.** The orbit-two space mod R is ⟨u,w,h1,h2⟩, of rank 1 + r_R. Label blocks give 2^s − 1 classes each, and the multiplicity profiles check out. So r_R = 3 forces d ≠ e', z ∉ Z, d, e' ∉ Z, and dim R ≥ 4. The listed alternatives are exhaustive (z = d; or z, d, e' distinct and independent, with dim(Q+Z) = 5 or the star Z ≤ Q). Correct.
- **§4.**
  - r_0 > 1, (30), and (31) when β*(F) ≠ 0.
  - β*(F) = 0 forces z_v = z (L7 §4). C∩K_N B_v = K_N(C∩B_v) ≤ U, and w* ∉ UW.
  - Law test: a line map that moves N transports every identity of M and N to P. This gives cl(P) = c, exp P = exp N, and V(N), V(M) ≤ R. The compose-through-target argument is valid.

  **In IVa, class c+1 and failure of (31) are excluded.** In IVb these conditions force every line map to preserve N. Correct.

## 3. Citations
The draft cites:
- L3 §§1–3, 7–8;
- L4b §1;
- L5 A0/Γ;
- L6b §§2–6;
- L7 §§1–7;
- CASETREE F4/F13;
- the c5L8 transvection L2/T2.

All of these are accepted. Lemma FF, pointwise arrow persistence and escape-index statements are explicitly avoided. No do-not-cite item is used.

## 4. Minor (non-blocking)
- "[C:W]=[C:U]=4a=2[N:J] by L3 §1": "4a" looks like a typo. The L7 reviewer already could not locate [C:W] = 2[N:J] in accepted files. Nothing in L9 depends on it, but it should be re-sourced or dropped.
- The GAP counts depend on the CPU cutoff. The draft should report them as "≥".

## 5. Verified sub-closures
- II: class(P) = c+1 is excluded.
- III: class(P) = c+1 is excluded.
- IVa: class(P) = c+1 is excluded.
- IVa: failure of (31) is excluded.
- I–III: dim R = 3 with z ∉ Z is excluded.
- I–III: r_R = 3 forces z ∉ Z and dim R ≥ 4.

## 6. Residual (still open)
- **I, II, III.** Class c, with (24)–(29) holding. If dim R = 3 then z ∈ Z and r_R ≥ 4. If r_R = 3, the §3b alternatives remain: z = d with dim⟨Z,z,e'⟩ = 4; dim(Q+Z) = 5; or the star Z ≤ Q.
- **IVa.** Class c and (31) hold. The law test gives exp P = exp N and V(N), V(M) ≤ R. If the liftable character kills F, then [K:K_DΛ_v] ≥ 2.
- **IVb.** Either class c with (31) and some line map moving N, or every line map preserves N (including K_D = 1).
