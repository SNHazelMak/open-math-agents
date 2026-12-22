# P1 — Verifier report 1 (independent)

**Verdict: correct.** I checked every step of `P1_gen.md` by hand. I found no
fatal or serious gap. The claim is new relative to the background: LEARNINGS
and O1–O3 only cover class ≤ 2 or prime centres. The local hypotheses the
proof actually uses survive an independent brute-force search, every
orbit-independent lemma survives a SmallGroups sweep, and the borderline
transcript reproduces byte for byte.

## A. Step-by-step audit

1. **§1 cyclic/abelian exclusion.** Correct. Aut(C_{2^n}) has order 2^{n-1};
   for odd p, Aut(C_{p^n}) is not a p-group. The orders strictly decrease, so a
   cyclic orbit cannot close. Elementary abelian of rank d ≥ 2 has GL(d,p),
   which is not a p-group.
2. **Propagation.** Correct. Conjugating τ_f by α gives α_W f α_V^{-1}, using
   the right composition order. A central α therefore satisfies α_W f = f α_V for
   all f ∈ Hom(V,W), so both maps are the same scalar λ ∈ F_p^×. Since λ has
   p-power order, λ = 1. Then α(x)x^{-1} lies in Z ∩ F = W, is fixed by α, and
   so α^p = 1. W ≠ 1 because P is nonabelian.
3. **(2).** Correct. It uses |A| = |P|·|Out|/p^r together with the max-order,
   then max-centre choice. The recurring "contradiction pattern" is sound: if a
   subgroup X acts trivially on V and Z and |XI/I| ≥ p^r, then A = XI acts
   trivially on V and Z. That puts T ≤ Z(A) with |T| = p^{rd} > p^r.
4. **Z ≤ F.** Correct. P = H × ⟨z⟩, and the upper and lower shears give
   |Out| ≥ p^{(r-1)+d(H)} with d(H) ≥ 2. The reduction "u1 l1 ≡ u2 l2 mod I ⇒
   u = ι l" is valid because both shear sets are groups and I is normal.
   Without Z ≤ F, τ_f need not be injective, so this step is genuinely needed.
5. **r ≥ 2.** Correct.
   - *r = 1, c = 2:* the group is extraspecial, and the O2 lemma (verified
     background) gives |A| > |P| except for D8.
   - *r = 1, c ≥ 3:* the Müller / Singh–Garg statement is confirmed: for P neither
     elementary abelian nor extraspecial, Aut^Φ(P)/Inn(P) is a nontrivial
     p-group. Equality in (2) then makes A act trivially on V, and on Z = C_p,
     which again gives a contradiction.
6. **§2.** Correct.
   - [B,F] = 1 and B^p ≤ Z.
   - I ∩ T ↔ B/Z, so t = rd − u < r.
   - C_P(B) = F follows by the codimension count.
   - B ≤ F follows by restricting to Hom(Y,Z): the alternating pairing factors
     through Y, giving t ≥ r when l = 1 and t ≥ l(r−1) ≥ r when l ≥ 2. This
     uses r ≥ 2 from step 5.
7. **§3 extension (4).** Correct.
   - Presentation: I rechecked that the normal copy of F is closed under
     conjugation by x_i^{-1}, because an injective endomorphism of a finite
     group is onto. The order is bounded by |F|p^d.
   - Relations:
     - Conjugation uses [B,F] = 1 and f([F,P]) = 1.
     - (x a)^p = x^p a^p [a,x]^{C(p,2)} holds because [a,x] is central.
     - [xa, yb] = [x,y][a,y][x,b] holds by direct expansion, using B ≤ F, B
       abelian and [B,F] = 1.
   - The parameter maps are homomorphisms B^d × L_D → Z, which gives count (5).
   - Composition stays in the family because f kills D ⊇ Z ⊇ f'(F) and
     σ(a'_i) ∈ B.
8. **(6) and (1).** Correct. An inner automorphism ι_g ∈ K_B forces g ∈ J,
   because it is trivial on P/B. It also forces g ∈ C_P(B) = F; note that this
   uses (3) from §2. Hence |I ∩ K_B| ≤ p^{u+v}. The algebra in (1) checks out:
   (d−1)(r(d−1)+1) − r·C(d,2) − r + 1 = r·d(d−3)/2 + d.
9. **§4.** Correct.
   - J/B embeds in Hom(P, B/Z) and is elementary.
   - For c ≤ 4: F ≤ J and F^p[F,P] ≤ B, so h = v.
   - The cases d ≥ 3 and d = 2 with h ≥ 1 contradict (1). In the remaining case
     F = B: c = 3, r = 2, u = 3, h_Z = 3, and then |A| ≥ p^{10} > p^7 = |P|.
10. **§5.** Correct.
    - h ≥ 1 by fixed points on the dual of the Frattini quotient of F/B.
    - |J| ≥ |J ∩ F| = p^{r+u+v} ≥ p^7.
    - A class-k group has order ≥ p^{k+1}, so |P/J| ≥ p^{c−2}.
11. **§6, setup.** Correct. Sharpness forces c = 5, d = r = v = 2, u = 3,
    h = 1 and J ≤ F. Then Φ(S)^p[Φ(S),S] ≤ H with index p in Φ(S), so it equals
    H.
12. **§6, p = 2 case.** Correct. y inverts x mod H in both D8 and Q8, so
    [x,y] ∈ x²H commutes with x. This gives [x²,y] = x⁴, and the left-hand side
    is ⟨x⁴⟩, of order ≤ 2.
13. **§6, odd p at S level.** Correct.
    - [y^p, x] = [y,x]^p [y,x,y]^{C(p,2)}, using γ_3(S) ≤ H central of exponent p.
    - p ∤ i ⇒ [w,x] = 1 ⇒ w^p = 1 ⇒ |H| ≤ p, a contradiction. Hence x^p, y^p ∈ H,
      w^p = 1 and H = ⟨[w,x],[w,y]⟩.
14. **§6, odd p in P.** Correct.
    - J is abelian, using γ_6 = 1. J^p ≤ Z, and [J,F] ≤ Z.
    - I re-expanded [xt,yq], [wk,xt] and [wk,yq] myself and got the paper's
      k, l, m.
    - The polycyclic presentation x > y > w > a > b > B has all commutators and
      powers in later terms, with order ≤ p^5|B| = |P|.
    - Every relation except the three powers is preserved.
    - x^{-p}(xt)^p = ∏ t^{x^k} is ≡ t^p[t,x]^{C(p,2)} ≡ 1 mod Z.
    - Count: p^{14−6} = p^8 automorphisms, at most |F:Z| = p^6 per Inn-coset,
      which gives ≥ p^2 = p^r outer classes and the contradiction pattern.

## B. Findings

1. **(cosmetic)** §6 writes (xt)^p x^{-p}, but the natural product of
   conjugates is x^{-p}(xt)^p. The two differ by conjugation by x^p and both are
   central, so nothing changes.
2. **(cosmetic)** "C_P(B) = F" (used in (6) and §6) holds only under (3), i.e.
   for the extremal P. The text uses it only there, but a remark would help: my
   first sweep, which applied it unconditionally, flagged D16 (SmallGroup(16,7)),
   where C_P(B) = ⟨r⟩ ≠ F and t = r.
3. **(cosmetic)** The finite-presentation arguments in §3 and §6 cite the
   standard facts only briefly: conjugation by inverses preserves the normal
   copy, and a polycyclic presentation bounds the order by the product of the
   relative orders. Both facts are standard and correct.
4. **(cosmetic)** In §4 for d = 2, the text says "impossible when v = h ≥ 1" and
   only implicitly concludes h = 0. The inequality (r−1)h ≤ r−2 gives h = 0
   directly.
5. **(cosmetic)** The Relevance section's literature comparisons (FA–T §3,
   Abdollahi–Ghoraishi) were not verified. They are not premises.

## C. Independent computations (GAP 4.16.1, this directory)

- **`V1_extremal.g` → `V1_extremal.out` (direct test of the proof's only local
  inputs).** I searched for every nonabelian P with elementary centre, Aut(P) a
  p-group, and either |Aut P| < |P|, or |Aut P| = |P| with |Z(Aut P)| ≤ |Z(P)|.
  P1 implies that the only such P with |P| ≤ p^10 is D8.
  - Ranges: 2-groups ≤ 256 (from the census, with Aut recomputed for
    candidates); 3-groups ≤ 729; 5-groups ≤ 3125; 7-groups ≤ 16807.
  - Result: the only hit is (8,3) = D8.
- **`V1_lemmas2.g` (runs `V1_lem_d`, `V1_lem_e`, `V1_lem_f`; earlier runs
  `V1_lem_a/b/c` used an over-strict inner-automorphism test, see B2).** Scope:
  every nonabelian group with elementary centre, of orders 16–128, 81, 243, 625
  and 729. Order 3125 was covered by `V1_lem_a`: there, every check that
  precedes the over-strict inner test passed, and the only flags were that
  test's false positives. Checks:
  - split case: |Aut| ≥ p^{r+1}|P/Z|;
  - [B,F] = 1 and B^p ≤ Z;
  - t ≥ r when l = 1 and t ≥ l(r−1) when l ≥ 2;
  - t < r and r ≥ 2 ⇒ B ≤ F;
  - u ≥ r(d−1)+1 ⇒ C_P(B) = F;
  - J/B elementary;
  - |K_D| ≥ p^{du + r·h_D − r·C(d,2)} for D = B and D = Z, with K_D computed
    exactly as a stabilizer subgroup of Aut(P);
  - inner conjugators in K_B lie in J, and also in F when t < r;
  - |IK_B/I| ≥ p^m when t < r;
  - c ≤ 4 and t < r ⇒ h = v.

  Result: **no failure.** There are 81 tight (t < r) cases. All 16 order-128
  cases with r = 2 have (c,d,r,u,h,v) = (3,2,2,3,0,0) and |K_Z| = p^{10}
  exactly, as §4 predicts.
- **`V1_border.g`.** I swept all groups of order p^5 (p = 2, 3, 5, 7) of class 3
  with Z(S) elementary of order p^2 ≤ Φ(S), |Φ(S)| = p^3 and S/Z nonabelian.
  - For p = 2 the shape occurs only for 9, 10, 13, 14, and none has
    Φ^2[Φ,S] = H, which matches §6 and the author's transcript.
  - For odd p such S exist (3, 4, 5, 6, 7, 8, 9, 12 and 14 groups), as the
    proof allows.
  - `V1_border2.g` confirms that for all of them S^p ≤ H, the derived subgroup
    has exponent p, and H = ⟨[w,x],[w,y]⟩, exactly the §6 S-level conclusions.
- **Re-run of `P1_check_border.g` (→ `V1_rerun_border.out`).** The output is
  identical to the author's transcript.
- **`P1_check.out` and `P1_check_layers.out`.** These were not re-run (too
  long). I checked their totals arithmetically: 58,760 = Σ NrSmallGroups(2^k ≤
  256); the 149 in-range images equal the histogram mass at exponents ≤ 8;
  52,927, 51,063, 203 and 52 = 16 + 36 equal the column sums.

## D. Scope note

The result is a genuine strengthening of O2 for elementary-centre p-group
orbits, which are the Sylow orbits of nilpotent cycles. It says nothing about
non-elementary centres or about non-nilpotent cycles, and it does not settle
MO 27861.
