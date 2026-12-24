# L6 adversarial review — `leaf_O6_plane_s1_eq`

**Verdict: minor.** E2b-I is fully proved and may be adopted as written. The two excluded E4b dual types (case 1 with \(E/B\) elementary, and both colour rows with \(E/B\) cyclic) are fully proved and may be adopted as written. The claim \(T_N>Z\) is true, but the draft asserts \(T_M\le U\) and \(J_M\cap T_M=1\) without a proof. Insert the sentence below before adopting \(T_N>Z\), the bounds \(|P|\ge32768\) and \(|P|\ge65536\), or any row that uses them. The constraint \(|P|\ge262144\) on E4b-2 is not proved: the sentence that \(c\in R\) does not show \(E_1\trianglelefteq P\). The leaf is not closed. **`leaf_O6_plane_s1_eq` stays OPEN** and its `sorry` stays. No Lean change.

Do not adopt §5.3 or the E4b-2 order as theorems.

## 1. Mechanical screen

GAP 4.16.1. Both scripts exit 0. Counts match §8.

`o6eq_actions.g`:

- Orders 16 and 32: eligible actions 22 and 818, of which 4 and 74 have cyclic quotient. All passed with \(e\) or \(ex\). Distinct resulting labels: 362.
- Admissible colour histograms: 714, with the script's two support assertions.
- Even-section rank-one models: 3.
- Dual sections through order 64: elementary \(0+6+22=28\), cyclic \(0+18=18\), plus 4 from `SmallGroup(32,6/7)×D8`.

`o6eq_diagonal.g`:

- Exponent-four abelian groups through order 64: cyclic-dual sections \(1+1+4=6\), inverted-generator tests \(8+16+416=440\).
- Square-index tests at orders 16, 32, 64: index-two \(4+17+50=71\), of which fourth-power checks \(3+13+37=53\).

These screens do not prove Lemmas 1–2 or §§3–6. The L5 pairing and label scripts are not load-bearing; they were not rerun.

## 2. Sources and the do-not-cite lists

Used, and allowed:

- Standing witness hypothesis \(M\simeq^* N\) (CASETREE §1). Not invoked where §3 needs it.
- `overIso`: the three groups strictly between \(N\) and \(P\) are pairwise isomorphic. F4 and minimum-witness descent (r2 Lemma 10, as used in L3).
- L3 `leaf_O6_draft.md` §§1 and 8: the action \(z_i\lambda_i\), \([B,y]=Z\), \(T_{G_i}=T_N\), parity, and normalization of lifts by \(H\). In the full projection \(H\) covers \(P/M\), so every exterior lift can be put in \(M\). The L3 warning about residue-2 lifts is only for the middle projection.
- L5 review §4 repair: under \(D\le H\) in the middle projection, \(H=N_0\) and \([B,y]=Z\) puts \(y\) outside \(H\).
- L3 `leaf_O8_draft.md` §§1–3 and §5, accepted in the O8 review: cover labels, half-counts, redundancy, and the gluing pattern. The draft rewrites the gluing for a proper top \(A\). It does not cite O8 as a black box for that step.
- c4 H2.1 / H2.2 and equal weight: \(C_P(E)=A\), \(C_P(B)=H\), \(C_P(C)=H_M\), \(E=BC\), \(A=H_M\cap H\), and \(P=H_MN\).
- Centre squares trivial by descent, proved in §3 before the assumption \(T_N=Z\). Thus \(Z(P)=R\) and \(Z(M)=U\).

Not cited, and not used: raw squares \(b_v\); complementary planes lifting to cyclic kernels; c3 H8.4; c3 C8; c1 H4.3 and H1.4; c4 CJ1; the r12 steps listed in CONTEXT; the class-3 part of r8 Theorem 21; r11 Theorem 18 as a proof; the unaudited order-8192 exclusion. The L5 yes proposal is re-derived, not cited as proved.

\(C\le E=Z(A)\), so \(C\) and \(E\) are abelian. This is used throughout and is in the setup.

## 3. E2b-I — accept

Lemma 1 is complete for the use made of it. If the histograms match and \(l\in Z\), both \(N\)-increments are plane colours, so \(J_N=J_DZ\). The matching forces at least two positive plane entries of \(m\); any two distinct lines generate \(Z\), so \(J_M\ge J_N\). If \(l\notin Z\), then \(n(l)>h\), both \(z_1,z_2\) already occur in \(D\), and again \(J_M\ge J_N=J_DZ\). Equality and \(Z\le J_N\) give \(J_{G_i}=J_N\). The 714 histograms are consistent with the support claims; they are not the proof.

Lemma 2 is complete.

- \(C_C(x)=I\), and \(cI\mapsto[c,x]\) is an injective homomorphism. In the elementary case its image is isomorphic to \(C/I\), hence of exponent 2. An involution inverted by \(x\) is fixed by \(x\), so the image lies in \(C_C(x)=I\). The phrase "killed by two" means this. It is not circular: the injection is already proved, and \(C/I\) is elementary in that case.
- The cyclic case uses that \(x\) inverts \(C/I\). A trivial action would put a order-4 commutator in \(I\), where \(x\) both fixes and inverts it. The two formulas for \([v,e]\) are the usual expansion in an abelian group and land in \(L\).
- The transvection case of \(g\) then produces \(a\in\{e,ex\}\) with \(C_C(a)=I\langle k\rangle\) and \(L\le[C_C(a),x]\). The cyclic and trivial-on-quotient cases give \([C,e]=L\).

The chain \(A<A\langle a\rangle<H\) is optimal of length two. Transport to \(M\), project the first step, and exclude direction 3 because \(H_3\setminus H\) is odd. The first colour is \(z_1\) because \(w\in E\) is moved by that line. Lemma 1 applies. No elementary-bottom hypothesis is used.

**E2b-I is closed.**

## 4. \(T_N>Z\) — true after one sentence

The centres, \(T_{G_i}=T_N\), \(T_M\ne T_N\), and \(J_N\cap Z=1\) are proved as written. The paragraph that claims to prove \(J_M\cap T_M=1\) proves only \(J_N\cap Z=1\).

**Repair.** A kernel isomorphism \(M\simeq^* N\) carries \(T_M=[C,M]\) to \(T_N=Z\) and carries \(Z(M)=U\) to \(Z(N)\). Thus \(T_M\le U\) is an elementary plane, distinct from \(Z\) because \(T_M\ne T_N\). The same isomorphism carries \(J_M\cap T_M\) to \(J_N\cap Z=1\).

Both projections use this.

- Middle, \(t\) moves \(T_M\): the fixed line is \(T_M\cap Z=\langle z_k\rangle\), the other two directions are shared, and \(Z\le J_M\). Then \(z_k\in J_M\cap T_M\), which is 1 only after the repair.
- Middle, \(t\) fixes \(T_M\): the strict pairing, \([C,t]\le U\), and the optimal edge \(A<A\langle e\rangle\) of colour in \(Z\) are correct and contradict \(J_N\cap Z=1\).
- Full: normalization into \(M\), at least two shared directions, then all three, \(I=R\), and \(q\ge8\), are correct once \(Z\le J_M\) forces \(T_M\cap Z=1\). That force is the missing intersection. The chain from \(A\) to \(Y\) has only one distinct order-2 label outside \(T_M\), because in the fixed case the first edge is chosen to be the projection jump and repeats \(\Delta\). Two lines of \(T_M\) therefore lie in \(J_N\), so \(T_M\le J_N\). Orders give \(J_N=J_DT_M\). Then \(J_XT_X=J_DZT_M\) on all five groups. Descent.

After the sentence, **\(T_N>Z\)** holds on the whole leaf, with no odd-lift enumeration.

## 5. Size — do not adopt until §4 is adopted

The formulas are correct once \(Z(P)=R\): \(|P|=16\ell|A|\), \(|P||R|\le|A||E|\), and a nonabelian group has \([A:Z(A)]\ge4\). Hence

\[
|P|\ge256\ell^2|R|[A:E]\ge1024q^2[A:E],
\]

using \(\ell\ge q\) and \(|R|\ge4\). The inequality \(\ell\ge q\) is the observation that \([N:H]\in\{1,2\}\) would force \(T_N=Z\). It does not need the repair. The numerical bounds do, because the boundary analysis uses §4.

If \(|P|\le16384\), the formula leaves only \(\ell=q=4\), \(A=E\), \(|R|=4\). E4b has nonabelian \(A\). E4c-nc and E2d have \(q\ge8\). E2b-I is closed. The survivor is E2b-II, all lifts even, \(B_0=U\). The unique nontrivial even coset of \(H\) has image \(Z\) of order 4, while \([B,t^2]\) has order at most 2, so \(t^2\in H\) and \(T_N\le R\). With the product coset this is \(T_N=Z\). After §4, this proves **\(|P|\ge32768\)** with no small-bottom enumeration.

§6 then rules out the abelian equality case. For \(\ell=4\), exactly one lift moves \(I\), the other two directions are shared, \([I:U]=2\), and \(B_0=U\). The upper colours of \(M\) are two plane colours absent from \(D\) and from \(N\). An index-4 upper cover in \(N\) would not add two order-2 colours, and a repeated colour would add only one, so the upper interval of \(N\) has length two with two new colours. If \(A\) is abelian, \(J_N\) is a central plane in \(N\), lies in \([C,H]\), and is centralized by \(H_M\). Thus \(J_N\le R\), disjoint from \(Z\), so \(|R|\ge16\). The formula then gives \(65536\) there as well.

After §4 and this paragraph, **every residual cell has \(|P|\ge65536\)**. Do not adopt either number until the §4 sentence is inserted. The extra E2b-II exclusion (an odd \(g\in N\) with \(g^2\in H\) and \([I,g]=\langle z_j\rangle\) creates a unique shared direction \(j\)) is correct and does not need the repair; in particular no such \(g\) exists when \(\ell=4\).

## 6. E4b split — two dual types closed, one bound not proved

The opening of §5 is correct: \([H_M,P]\le A\) and \([H,P]\le A\) by normality and the recorded intersections, without \(P/A\) abelian. The upper colour of \(N\) is \(\delta\notin Z\), repeated, and \([E,t]\cap R=\langle\delta\rangle\). Exactly one direction is shared. \(E/C\) is elementary: a square representative of \(wC\) would be centralized by the shared element, which kills squares in the abelian group \(E\) and moves \(w\). The histogram reduction to

1. \(c=z_1\), \(h=d(\delta)=0\),
2. \(c\notin Z\cup\{\delta\}\), \(d(c)=1\), \(h=d(\delta)=0\),

is complete, including the redundant-colour count for \(h=1,n(c)=0\). In both rows \(J_N\cap Z=1\).

### 6.1 Case 1 with \(E/B\) elementary — accept

\(\delta\) is special in \(N\). For a colour absent from the increments, intersecting with \(A\) and adjoining \(E\) does not lose a special \(C_4\)-interval, because a lost step would be an increment. Cancelling the \(D\)-colours leaves a special interval of colour \(z_1\) in \(M\).

\(Y\) abelian means \(Y\le C_M(Y)=Y^*=K\), so \(F\le Y\le K\le L'\). The four copies of \(z_1\) are exactly this interval and its dual. \(L'A=H_M\), and \(KA=H_M\) would make \(L'/K\) elementary, contradicting \(C_4\). One step lies above \(A\) and one below \(E\). The stated intersections follow by the two transpositions. The element chase produces \(p\) with \([p,b]=z_1\) and \([p,\tilde v]=1\).

The test "\([a,V]\le Z\) implies \([a,V]=1\)" for \(V\) between \(E\) and \(A\) is proved in the section and replaces the abelian quotient used in O8. Conjugate comparison, using \([H_M,P]\le A\) from the opening, puts \(p\in E\), then \(p\in B\setminus(I\cup wI)\). Thus \(B=I\langle w,p\rangle\). Here \(F_*=[I,D]\trianglelefteq P\), so \(p\) normalizes \(F_*\) and \([B,D]=F_*\). But \(F_*\le T_M\), so \(T_N\le T_M\), and descent applies. This does not need \(E\) elementary, only \(E/B\) elementary.

**This dual type is closed.**

### 6.2 Both colour rows with \(E/B\) cyclic — accept

The root set \(\mathcal R_X\) is intrinsic. \(B=B_iW\) preserves squares and the \(\pm1\) condition, and \(h_i\) fixes the adjusted root, so \(\mathcal R_{G_i}=\mathcal R_N\).

Since \(E/B\) is cyclic, \(p=[v,t]\) generates \([E,t]\cong C_4\), is fixed by \(t\), and has square \(\delta\). Commutation on the abelian group \(E\) gives \(\delta\in\mathcal R_N\).

A root witnessing a member of \(\mathcal R_M\) cannot cover \(C/I\): a nonshared lift normalized into \(M\) would have to invert \(p\), but its difference on \(p\) lies in a plane line and \(\delta\notin Z\). It therefore fixes \(v\). It acts trivially on \(C/I\) and by a line on \(I\), so its fixed index on the abelian group \(C=I\langle v\rangle\) is at most 2. The weight test puts it in \(H_M\), contradicting nonsharing. Thus every such root may be moved into \(I\) by the central involution \(u\), and \(\mathcal R_M\subseteq\mathcal R_N\). Equality gives a common nonempty set (\(\delta\) is a member). The subgroup it generates lies in \(D\) and is characteristic in each of the five groups. Descent.

**Both colour rows with \(E/B\) cyclic are closed.** The argument does not use which of the two histogram rows is in force.

### 6.3 E4b-2 order — do not adopt

The survivor is the full row with \(q=4\), \(A\) nonabelian, \(E/B\) and \(E/C\) elementary, exactly one shared direction, increments \(z_1,c\) against \(\delta,\delta\), and the stated half-counts. That description matches the reduction.

The bound \(|P|\ge262144\) needs \(c\in R\). The draft says \(E_1\) and \(H_M\) are normal and \([E_1,H_M]=\langle c\rangle\). \(H_M\) is characteristic in \(M\trianglelefteq P\). \(E_1=C_E(m_1)\) is the partner of one of the three index-2 members above \(A\), not shown to be normal in \(P\). A normal order-2 commutator would be central; that hypothesis is not proved. \(\delta\in R\) is proved. Do not adopt \(|R|\ge16\) or \(|P|\ge262144\) on this row until \(c\in R\) is proved. The row stays open either way. The separate tests \([v,D]\not\le T_M\) and \([v,D]\not\le T_N\) are correct and do not need \(c\in R\).

§5.3 is a list of necessary conditions, not a closure. The square script is consistent with it. It was not re-proved line by line. Do not adopt it as a theorem.

## 7. Disposition

Adopt now:

- **E2b-I**, closed.
- **E4b, case 1, \(E/B\) elementary**, closed.
- **E4b, \(E/B\) cyclic, both colour rows**, closed.

Adopt only after the §4 sentence:

- \(T_N>Z\) on the whole leaf.
- \(|P|\ge32768\), and then \(|P|\ge65536\) on every residual cell, using §6 for the abelian \(\ell=q=4\) boundary.
- The E2b-II restriction that an odd square in \(H\) forces a unique shared direction. This clause itself is already proved; the global size is what waits.

Do not adopt:

- \(|P|\ge262144\) on E4b-2, until \(c\in R\) is proved.
- §5.3.

Still open, with the constraints of §7 that do not depend on the unproved sentences:

| Row | Status |
|---|---|
| E4b-2 | Open. Full, \(q=4\), nonabelian \(A\), both sections elementary, one shared direction, the colour row of §5. The order 262144 is not adopted. |
| E4c-nc | Open. Full, \(q\ge8\), \(H/A\) noncyclic. |
| E2b-II-small | Open. Middle, all even, \(\ell=4\), exactly two shared, \([I:U]=2\), \(J_N\cap Z=1\). |
| E2b-II-large | Open. Same projection and parity, \(\ell\ge8\). |
| E2d-I, E2d-II | Open. Middle, \(q\ge8\), \(H/A\) noncyclic, \(D\not\le H\). |

The index lower bounds \(\ell\ge q^2/16\) (full) and \(\ell\ge q^2/8\) (middle) are correct and do not close any row.
