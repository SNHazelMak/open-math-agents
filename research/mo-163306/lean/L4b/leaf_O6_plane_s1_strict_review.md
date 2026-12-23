# Review: `leaf_O6_plane_s1_strict` (L4b)

**Verdict: MINOR.** The leaf stays open. The one claimed closure is proved: non-elementary \(C\) with \(C^2\le B^2\). The split into S2, S4a and S4b is exhaustive after the two-line repair in §3, not by the printed step 4 or step 7. Do not copy repaired L4 or the transfer paragraph as written. Do not replace `leaf_O6_plane_s1_strict` by a proof of `False`.

## 1. Mechanical screen

Re-ran `lean/L4b/n2_check.g` under GAP 4.16.1 through the cygwin launcher. Exit 0. Same unbound-global warning on `Centralizer` as in the draft; it resolves at runtime and is harmless. Output matches the draft:

`tested=297 fails=0`

The script checks N2's restriction statement, and join/meet closure of \(\mathrm{CD}(G)\), on every non-abelian group of order 32 and every 7th SmallGroup of order 64, for maximal \(X\) with \(m(X)=m(G)\). It does not see the leaf, and it does not test the centralizer-product formula.

A separate screen, `lean/L4b/n2_centralizer_review.g`, checked \(C_G(Y_1\cap Y_2)=C_G(Y_1)C_G(Y_2)\) on all CD pairs in every non-abelian group of order 32: `prod_tested=10500 prod_fails=0`. That is a sanity check of Isaacs, not a proof.

No configuration of the leaf itself is small enough to search. Case 2 has \(|P:D|=16\), and the CD maxima are already past the SmallGroups range used here. The draft claims no such search.

## 2. Citation audit

| Cited input | Status |
|---|---|
| planeStrict hypotheses | Skeleton `O6.planeStrict`: plane, \(s=1\), \(m(M)=4m(D)\), \(CD=M\), \(C\cap D\le A\), \([BD:D]=2\), \(\mathrm{imageN}\in\{2,4\}\). |
| (F1)–(F4), (F6) | L3 `leaf_O6_draft.md` §§1 and 8, accepted in `L3/leaf_O6_review.md`. \(C\) projects onto the plane; \(w\in Z(N)\), \(w^2=1\), \(W\le D\), \(B=B_iW\). |
| (F5) | L3 §9: \(C^2=B^2\neq 1\) descends. The functor is \(X\mapsto K_X^2\). \(B_i^2=B^2\) because \(B_i\le N\), \(w\in Z(N)\) and \(w^2=1\). Tool is r2 Lemma 10, accepted in CONTEXT. Not lift-independence of the raw squares \(b_v\). |
| L1, L2 | L4 draft, re-readable from L3 §1 and the CD calculus. \(C=Z(H_M)\) is abelian; \([C:C\cap D]=[M:D]=4\); \(w\notin C\); \(S=UW\). |
| \(M\cong N\) | Problem hypothesis. Any isomorphism sends \(K_M\) to \(K_N\), so \(C\cong B\) and \(|H_M|=|H|\). Rickard: it need not come from an automorphism of \(P\), and it need not preserve \(D\). |
| Isaacs, FGT §1G | Standard theorem: \(\mathrm{CD}(G)\) is a sublattice, and \(C_G(Y_1\cap Y_2)=C_G(Y_1)C_G(Y_2)\). Not on a do-not-cite list. Project H2.1 is only the weight form \(m(P)=m(N)\), which is not used as a substitute for this formula. |

No use of lift-independence of raw squares, H8.4, C8, CJ1, r12 Lemmas 6/18/27, “complementary planes lift to cyclic kernels”, H4.3, H1.4, or the unconditional class-3 half of r8 Theorem 21.

## 3. Repaired L4. Conclusion true; printed steps 4 and 7 are not proofs.

Steps 1–3 and 6 are correct.

- \((H_M\cap H_i,\ CB_i\cap X_i)\) is a commuting pair in \(X_i\).
- \(P/D\cong C_4\times C_2^2\) and \(X_i/D\) is a line, so \(P/X_i\cong C_4\times C_2\).
- N2 plus the sublattice theorem puts \(H_M\cap H_i\) and \(CB_i\) in \(\mathrm{CD}(P)\), with product \(m(P)\). The \(X_i\)-weight is \(m(P)/[CB_i:CB_i\cap X_i]\).
- Once that index is 4, the pair is optimal in \(X_i\), so \(H_M\cap H_i\le H_{X_i}\) and \(K_{X_i}\le CB_i\cap X_i\).

**Step 4 is false as written.** \(B_i\le D\) does give \(CB_i\le M\). It does not give \(CB_i\le X_i\): \(C\) need not lie in \(G_i\).

Repair. \(C\) covers \(M/D\) (L3 §8) and \(X_i/D\) is only a line, so \(CX_i=M\) and \([M:X_i]=[P:G_i]=2\). If \(B_i\le D\le X_i\), then \([CB_i:CB_i\cap X_i]=2\), and the weight is \(m(P)/2=2m(D)>m(X_i)\). Thus \(B_i\not\le D\). Combined with \([B:B_i]=[BD:D]=2\), this still gives \(B_iD=BD\).

**Step 5 is then correct.** \(B_i\le M\) would force \(B=B_iW\le M\cap N=D\), contradicting \([BD:D]=2\). So \(B_i\not\le X_i\). Its image in \(G_i/X_i\cong C_4\) is the order-2 subgroup, while the image of \(C\) is \(M/X_i\), outside \(G_i\). Those two order-2 subgroups of \(P/X_i\) are distinct, so \([CB_iX_i:X_i]=4\). The weight is \(m(D)=m(X_i)\).

**Step 7 does not prove \([B:I]\ge 4\).** “\(C\not\le BD\), otherwise \(X_i\) would carry a heavier pair” is not an argument, and that non-containment is not the index. The fact is true, and it does not need L4:

1. \(CD=M\) and \(M/D\cong C_2^2\), so \([C:C\cap D]=4\).
2. \(I=B\cap C\le M\cap N=D\), hence \(I\le C\cap D\).
3. \(C\cong B\), so \([B:I]=[C:I]\ge 4\).

Use this, not step 7, wherever the draft cites “\(a\ge 4\) by repaired L4”. Since indices are powers of 2, \([B:I]\in\{4\}\cup[8,\infty)\). With \(\mathrm{imageN}\in\{2,4\}\), the three branches S2, S4a, S4b exhaust the leaf.

## 4. New lemmas

**N1(1), (2), (4). Proved.** For \(x\notin N\), write \(x=h_in\). Then \([w,x]=z_i\neq 1\) because \(w\in Z(N)\) and \(z_i\in R\). So \(C_P(w)=N\), \(C_M(w)=D\) and \(C_C(w)=C\cap D\). Also \(w\in S\) (L1), so \(\mathcal Z=[C,w]\le T_M\), and \(\mathcal Z=[B,y]\le T_N\) for \(y=h_1h_2h_3\in N\) by the accepted character calculation in L3 §1.

**N1(3). Proved in this leaf only.** Centrality of the values makes \(m\mapsto[m,w]\) a homomorphism. \(MN=P\) makes the image on \(M\) all of \(\mathcal Z\). \(CD=M\) makes \(C\) cover \(M/D\), so \([C,w]=\mathcal Z\). The parenthetical “transfers verbatim to `plane_s1_eq`” is false: `planeEqual` does not have \(CD=M\).

**N2. Proved.** For \(Y\le X\) one has \(C_X(Y)=C_G(Y)\cap X\). Equal maxima squeeze both inclusions. Consequences (a), (c), (d), and the index identities in (b), are correct. The inequality \(a\ge\mathrm{imageN}\) is the containment \(H_M\cap H\le H\cap D\). Replace “\(a\ge 4\) by repaired L4” by §3 above.

**N3. The recorded part is proved; the flagged claim stays open.** Transport of N1 along an abstract isomorphism \(f:M\to N\) gives \(C_N(v)=D'\), \(N/D'\cong C_2^2\), \(f(C)=B\), \(f(H_M)=H\), \(BD'=HD'=N\), and \(t^2\in D'\) because \(N/D'\) is elementary. Hence \(D\neq D'\) and \(DD'\in\{D_2,N\}\). The note that \(DD'=N\) is unverified is accurate, and that claim is not used. The used consequence \(T_N=[B,D']\) is the computation \([B,HD']=[B,D']\), since \(H\) centralizes \(B\).

**N4(a)–(c). Proved.**

- (a) \(C\) abelian and \(CD=M\) give \([C,M]=[C,D]\).
- (b) The same with \(HD=N\) gives \(T_N=[B,D]\) when \(\mathrm{imageN}=4\). With N3, \(T_N=[B,D']\).
- (c) \(\mathrm{imageN}=2\) and \([BD:D]=2\) put both \(H\) and \(B\) in the unique index-2 overgroup \(D_2\) of \(D\) in \(N\). The pair \((H,B)\) then forces \(m(D_2)=m(N)\). Transport gives an index-2 subgroup \(D^{*2}\le M\) containing \(H_M\) and \(C\), hence of full \(M\)-weight, and \(D\not\le D^{*2}\) because \(CD=M\). The asymmetry is real and is not a contradiction: \(f\) need not preserve \(D\). Correctly left unused as a closure.

**N4(d) and the \(\Gamma\)-idea.** Sketches. Not used. Do not quote them.

## 5. The closed piece

**Non-elementary \(C\) with \(C^2\le B^2\) is closed.** Here \(G^2\) means the subgroup generated by squares, as in L3 §1, not the derived subgroup. \(C\) is abelian (L2). Non-elementary therefore means \(\exp(C)>2\), so \(C^2\neq 1\). An isomorphism \(M\to N\) sends \(C\) to \(B\), hence \(|C^2|=|B^2|\). Containment of finite subgroups of equal order forces \(C^2=B^2\). (F5) excludes that. This sits inside every branch and does not close any of them.

The two companion rows stay open, as marked: \(C^2\not\le B^2\), and elementary \(C\).

## 6. What must not be encoded

- **Transfer to `leaf_O6_plane_s1_eq`.** False. Repaired L4 uses \([BD:D]=2\), \(CD=M\), \(m(M)=4m(D)\) and (F6). N4(a) and N1(3) use \(CD=M\). `planeEqual` has equal weight, not those strictness hypotheses. N2 is general and does transfer. N1(1)–(2) do not need \(CD=M\); N1(4) uses \(w\in S\), which is the \(s=1\) lemma L1, so it is not an all-of-O6 fact.
- **S4a residual.** \(B\cap D=IW\) is asserted in the L4 draft and cited here only inside an open goal. It is not proved in this draft. The missing commutator estimate is correctly marked missing.
- **S4b residual.** The weight identity \(|C_D(C)|=|A||E|/(4|C\cap D|)\) is L2. The hoped inequality is not proved.
- **Near-witnesses.** cand_10 and cand_11 are line-shaped. They do not constrain S2, S4a or S4b. No witness for those branches is claimed, and none was found by the screens above.

## 7. Status to keep

| Piece | Status |
|---|---|
| Leaf `leaf_O6_plane_s1_strict` | OPEN. `sorry` stays. |
| \(C\) non-elementary and \(C^2\le B^2\) | CLOSED, by §5. |
| S2: \(\mathrm{imageN}=2\) | OPEN. N4(c) may be used. |
| S4a: \(\mathrm{imageN}=4\) and \([B:I]=4\) | OPEN. |
| S4b: \(\mathrm{imageN}=4\) and \([B:I]\ge 8\) | OPEN. |

The split may be encoded only with the §3 repair in place of steps 4 and 7. N2, N4(a) and N1(1)–(3) are safe helper lemmas inside this leaf.
