# Review of `L3/leaf_O6_draft.md` (adversarial verifier, round L3)

**Verdict: accept** for the sub-branch closures the draft claims. The draft does not claim
`leaf_O6`, so the leaf stays **OPEN** and its `sorry` stays. It now has three explicit residual
sub-branches, listed at the end.

## 1. Mechanical screen

- I ran `leaf_O6_check.g` (GAP 4.16.1, about 20 s). The output is in `leaf_O6_review_check.out`
  and every assertion passed ("O6 controls passed"):
  - mixed control, order 1024: parities [T,T,F]; exterior top involutions [48,48,0]; [S:U]=8.
  - s1 control, order 32768: [S:U]=2; top sizes [16,16,8]; |F|=4.
  - s2 control, order 16384: [S:U]=4.
  - q=4 plane control, order 8192: parities [F,T,T]; exterior counts [0,0,192].

  These groups are sanity controls for the invariants the draft computes, not witnesses. None of
  them contradicts a draft claim. In particular, the mixed-control exterior counts (48,48,0) match
  §5: the exterior members sit on the odd lines.
- I also wrote my own check, `leaf_O6_review_loc.g`. It tests the §2 localization claim on every
  non-abelian group of order 16, 32 and 64 whose top centralizer K is elementary abelian (128
  groups). The claim is that every elementary abelian subgroup of maximal order lies in H and
  contains K. There were 0 failures.

## 2. Sources

- **c4 H2.7, the trichotomy.** It is accepted in CONTEXT, and its hypotheses are exactly what §1
  proves:
  - P/N ≅ C2²;
  - [W:C_W(P)] = 2;
  - every line moves W;
  - H_{G_i} ⊄ N.

  The draft cites only alternative 1 (distinct K_{G_i} ⇒ m(P)=m(N)), and the hypothesis
  `Independent` supplies that.
- **H2.1, H2.8, H2.9 (minor), c3 H5.4/H5.5/H5.7, and the descent rule (r2 Lemma 10).** All are
  proved items in CONTEXT.
- **Do-not-cite lists.** I checked every citation against them. The draft uses none of those
  items. Its other steps are proved inline.

## 3. Step-by-step check

**§1, common facts. Correct.**
- No G_i has a central involution outside N (square-subgroup argument).
- R ≤ W, [W:R]=2, C_W(G_i)=R, U ≤ D, U∩W=R, and [u,t] ∈ R∖1.
- m(G_i)=m(N)=m(M), by W-replacement plus monotonicity.
- [H_i:H]=[B:B_i]=2, H_i ⊄ N, and B=B_iW.
- The z_i span a plane. Because the characters are independent, [B,y]=Z.
- T_{G_i}=T_N ≤ ∩B_i and [T_{G_i},G_i]=[T_N,N]. The descent clauses need only inclusion, which
  holds.

**§2. Correct.**
- Top involutions on odd lines transfer through H_i ≅ H_j.
- a(G_i)=a(N)=a(M).
- Largest elementary subgroups localize into H_X ⊇ K_X when K_X is elementary. My GAP test above
  agrees.
- Descent from a common family ⟨𝓛⟩ holds because the family's intersection with every
  intermediate group is the same.

**§3–4, plane, s ≥ 2. Closed.**
- m(D)=m(M): a line costs 2 against the gain from moving W, and a plane costs 4 against
  [S:U] ≥ 4.
- H_M∩D=A, E=CS, q ∈ {2,4}, and [H:A]=q.
  - *Minor:* the text uses H∩D=A implicitly. Only [H:A]=q is needed, and that follows from
    |H|=|H_M|.
- E is elementary, by square descent.
- H ≤ D is impossible. HD=N forces s=2 and T_M=[E,D]=T_N, which is impossible.
- Plane with q=4 and [HD:D]=2:
  - S ≤ B and B=IS;
  - there is at most one odd line;
  - on even lines, m_i ∈ H_i and λ_i(I)=0;
  - not every line is even, so 𝓛(M) ⊆ D and descent applies.

**§5, line case with an odd lift, any s. Closed.**
- m(D)=m(M), H_M∩D=A, E=CW elementary, [HD:D]=2, B=IW, H_0=H_MH, and B_0=I.
- If line 1 or line 2 is odd, transfer puts the top involutions of both H_M and H in A. So
  ⟨involutions of tops⟩ is common to all the groups and descent follows.
- This covers the both-odd and mixed cases.

**§6, both-even line. Closed for s ≥ 3 (impossible) and for s=1 with [D:A]=2.**
- Choice of t; P/A ≅ Y×C2²×C4; U ≤ I; I∩S=U; s ≤ 2.
- [k,e] ≠ 1 and [k,h_i] ∉ ⟨z_i⟩.
- Each G_i has an exterior 𝓛-member Q_i. Each Q_i either projects fully or satisfies
  [k,h_i] ∈ [k,e]⟨z_i⟩.
- Transport step: f(w) ∈ A−E and f⁻¹(k) ∈ A−E. This uses the coset bijection,
  C_M(E)=C_N(E)=A, and the comparison of |Y²| with 2|Y²|.
- Small case, s=1 and |Y|=2:
  - [k,y]=c_1c_2 ∉ Z, so yA contains no involution;
  - exactly one Q_i projects fully;
  - [k,f(h_1)] ∉ T_N;
  - v ∈ (Q_1∩A)E, which gives the contradiction.

**§7, both-even line with s=2. Closed.**
- k ∈ S∩(C−I), u_0 ∈ U−R, z ∈ R, c ∈ R.
- T_M=F⟨c⟩, second commutators are trivial, T_N, T_M ≤ R, and c ∉ T_N.
- M/H_M and Y are elementary.
- Every x ∈ H_i−H has fixed index 4 on E, so both Q_i project fully.
- h_0, h_1, h_2 can be taken to be involutions.
- z ∈ F, by the 𝒟-coset injection plus the extra h_1.
- Special-plane count: φ injects the special planes of L into those of Y, and all of those lie in
  Y_0 ⊆ L. J ⊄ Y gives the contradiction.
  - *Minor:* J∩Y = ⟨h_1h_2⟩ ⊆ Y_0 is harmless, but the text should say so.

**§8, plane with s=1. Reductions correct, one subcase closed.**
- Equal-weight reductions are correct.
- Closed subcase: q=4, C elementary, [HD:D]=2, an odd direction, and some I ≤ B_i. These give
  H_M∩G_i ≤ H_i, and then the §4 argument applies verbatim.
- Strict-weight reductions are correct, though the ratio argument is terse:
  - C projects onto the plane, and C∩D ≤ A;
  - the μ_i are equal;
  - m(M)=4m(D);
  - |BD/D|=2.

  These sit inside a branch that stays open.

I found no error.

## 4. Disposition

**Closed:**
1. (r,d)=(1,1), b=2, independent, with a plane [H_MD:D]=4 and s ≥ 2 (§3–4).
2. Line [H_MD:D]=2 with at least one odd lift (both odd or mixed), any s (§5).
3. Both-even line with s ≥ 3: impossible (§6).
4. Both-even line with s=2 (§7).
5. Both-even line with s=1 and [D:A]=2 (§6).
6. Plane, s=1, equal weight, q=4, C elementary, [HD:D]=2, an odd direction and some I ≤ B_i
   (§8).

**Open (new residual sub-branches of O6):**
- **O6.plane.s1.eq:** plane, s=1, m(D)=m(P), q ≥ 4, [HD:D] ∈ {2,4}, excluding closed item 6.
- **O6.plane.s1.strict:** plane, s=1, m(M)=4m(D), C projects onto the plane, C∩D ≤ A,
  |BD/D|=2, [HD:D] ∈ {2,4}.
- **O6.line.evenEven.s1.big:** both-even line, s=1, [D:A] ≥ 4.

**Lean:** no Lean change has been made. `leaf_O6` stays `sorry`. The CASETREE should split O6
into the three residuals above.
