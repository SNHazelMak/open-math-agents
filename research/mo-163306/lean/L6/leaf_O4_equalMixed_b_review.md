# L6(b) review: `leaf_O4_equalMixed_b_draft.md`

**Verdict: minor.** EM-ext-res is closed, and the two kernel-cell exclusions
(maximum elementary subgroups must meet \(N-D\) and \(M-D\); \(K_0=UW\) dies)
are proved. The leaf stays open. One load-bearing sentence in §2 cites the
wrong reason; the repair is one line and does not change the conclusion.
Spell it out before CASETREE absorbs the text.

## 1. Mechanical screen

Reran `L6/leaf_O4_equalMixed_b_check.g` on GAP 4.16.1. Exit 0, no
`Assert(0,…)` failure. Counters match §6 exactly:

```
replacement: [ 177, 136, 769, 2, 214 ]
actions: [ 19, 3, 10, 6, 3, 3 ]
cyclic quotient: [ 267, 232, 205 ]
```

These are local screens, not witnesses. The action script skips flag
triples of odd sum (`Sum(flags) mod 2 <> 0`), so it does not test
disagreeing parities. That does not touch the written exponent argument,
which already forces images into \(V\times 2C_4\).

## 2. Citation audit

Used facts, all citable:

- minimum-witness Case 2 setup, \(U,W\le D\), \([W:R]=2\), \(Z(G_v)=R\)
  (c4 H3; reviewed L5 §1; CASETREE elementary centres);
- F13 descent (`CONTEXT.md` r2 Lemma 10; CASETREE F13), including
  \(J\le D\) and the same iso-invariant rule on \(M,N,G_v\);
- L5 §1 class-size-two transport (\(x=f^{-1}(u)\in X\),
  \(C_P(F)=BW\)), accepted by `L5/leaf_O4_equalMixed_review.md`;
- \(G_v\simeq G_w\), and involutions of \(N\) lie only in \(D\cup Dt^2\).

No do-not-cite item is used: not raw squares \(b_v\), not H8.4/C8, not
CJ1, not the r12 steps, not \(C_P(M)=Z(M)\), not \(Z(P)\le D\). The
argument uses only \(\Omega_1 Z(P)=R\le D\).

## 3. Step check

**§2 lemma.** Correct after one repair.

- Rechoosing \(w\in Q\cap(W-R)\) does not change \(z_v\), since
  \(W-R\) is a single \(R\)-coset and \(R\le Z(P)\).
- \([\Gamma_M:\Gamma_D]=4\): the four \(D\)-cosets of \(M\) act differently
  on \(w\).
- **Repair.** The written “thus” does not put that index on \(\Gamma_N\).
  Action on \(w\) does not separate \(N/D\), and \(f\) need not preserve
  \(D\). Insert: conjugation by \(f\) gives \(|\Gamma_N|=|\Gamma_M|\), and
  \(\Gamma_D\) is the same subgroup, so \([\Gamma_N:\Gamma_D]=4\). The
  quotient is then \(C_4\), and \(C_N(Q)\le D\). With that sentence,
  \(C_P(Q)\le D\) and \(P/D\hookrightarrow\Gamma_P/\Gamma_D\) are correct.
- \(\mathcal R\) is elementary abelian, and each \(h_v\) lies in it because
  \(Z=\langle z_v\rangle\le Q\cap R\).
- \(C_Q(N)=Q\cap W\), and \(\Gamma_Y\cap\mathcal R\le\mathcal A_Y\).
  Orders of \(\mathcal A_M\) and \(\mathcal A_N\) agree by \(f\).
- If \(\mathcal A_N\le\mathcal R\), the image \(S\le V\times 2C_4\)
  projects onto \(V\), so \(|S|=4s\) with \(s=|S\cap 2C_4|\in\{1,2\}\) and
  \(|S\cap V|\ge 2s\). Hence \(|\mathcal A_M|\ge 2|\mathcal A_N|\). This
  includes graphs of characters. The even-coordinate hypothesis is
  redundant, as claimed.
- Then some \([q,n]\in W-R\), \(Q'=[Q,N]\trianglelefteq P\), \(Z\le Q'\),
  \([Q,P]=Q'\), and \(f(Q')=Q'\). The same \(h_v\) satisfy
  \([Q',h_v]\le Z\). A 2-group on a nonzero \(\mathbb F_2\)-space has a
  nonzero fixed functional, so \(Q'<Q\). Minimality fails.

**§3 theorem.** Correct, and it uses the repaired lemma.

- If every maximum elementary subgroup of one kernel lies in \(D\),
  isomorphism and the containment \(\mathcal A(D)\subseteq\mathcal A(N)\)
  force the three families to be the same set. Their intersection \(Q\)
  is normal in \(P\), fixed by \(f\), and contains \(W\) (adjoining
  \(W\le\Omega_1 Z(D)\) preserves elementary abelian groups).
- An elementary subgroup of a line outside \(N\) misses \(w\), and
  \((A\cap N)\langle w\rangle\) is elementary of the same order in \(N\).
  Thus \(a_1(G_v)=a_1(N)\).
- If one line has no exterior maximizer, all three lines have family
  \(\mathcal A(N)\). Then \(Q\) is the same iso-invariant subgroup of
  \(M,N,G_v\), and F13 applies.
- Otherwise each line has an exterior maximizer. Its generator is an
  involution, so its \(C_4\)-coordinate lies in \(2C_4\), and
  \([Q,h_v]=\langle z_v\rangle\). §2 contradicts.
- So some maximum elementary subgroup of each kernel escapes \(D\).
  Under \(d_0=0\) every involution of \(N\) lies in \(D\), so EM-ext-res
  is impossible. The same sentence kills, in both kernel cells, every
  row whose involutions in \(N-D\) (resp. \(M-D\)) miss all maximum
  elementary subgroups.

The square-bound extension is also correct: the class is
isomorphism-closed and subgroup-closed, adjoining \(W\) and replacing
\(A\) by \((A\cap N)\langle w\rangle\) do not enlarge squares, and §2 no
longer needs even coordinates. These are simultaneous filters, not one
subgroup attaining every bound.

**§4.** Correct on both kernel cells (\(d_0>0\)).

- \(\operatorname{inv}(M-D)=\operatorname{inv}(N-D)=d_0\), so \(M-D\) has
  an involution. \(C_P(w)=N\), so \(V_M\le D\) and then \(V_M\le K_0\).
  The exterior involution keeps \(w\notin V_M\). \(U\le V_M\) is immediate
  from \(U\le Z(M)\) and should be written; it is not a false step.
- Involutions of \(N\) lie in \(D\langle t^2\rangle\), which centralizes
  \(U\), so \(UW\le V_N\). An element of \(V_N-D\) would split
  \(T(N)=T(D)\times\langle x\rangle\) and give \(|V_N|=2|K_0|\),
  contradicting \(|V_M|=|V_N|\). Thus \(V_N\le K_0\). Since \(w\in K_0-V_M\)
  and both groups are 2-groups, \(|K_0|\ge 2|V_N|\ge 2|UW|\). This is (1).
  In particular \(K_0=UW\) is impossible.
- If \(V_N=UW\), then \(V_G=U\) on every line: \(U\le V_G\le V_N\) and
  \(w\notin V_G\). The L5 transport gives \(V_M=U\langle x\rangle\) with
  \(x\in X\) and \([x,F]=\langle z_0\rangle\). The subgroup \([V_M,M]\) has
  order 2 and is normal in \(P\), so \(z_0\in R\). Equality \(z_0=z\) would
  make \(Y\mapsto[V_Y,Y]\) cut out \(\langle z\rangle\) on \(M,N\) and all
  three lines, contradicting F13. This is (2).
- At \([K_0:UW]=2\), necessarily \(V_N=UW\) and \(K_0=UW\langle x\rangle\le X\),
  with \([K_0,D]=\langle z_0\rangle\) and \([x,t^2]\in\langle z\rangle\).
  Some exterior involution \(t^2d\) has commutator in
  \(\{z,z_0,zz_0\}\). And \(C_G(V_G)=C_G(U)\) is the even subgroup, so a
  line isomorphism preserves that actual subgroup.

**§5.** The three rows are exhaustive and disjoint, as necessary
conditions only. Elementary images in \(N/D\simeq C_4\) have order at most
2, and an exterior elementary subgroup of \(M\) misses \(w\), so its trace
in \(D\) has order at most \(m/2\). Thus \(a_1(N)\in\{m,2m\}\). The line
versus plane split covers \(a_1=m\); the trace statements for \(a_1=2m\)
are forced. No fourth row remains. The draft does not claim these rows
are realizable, and it does not claim the leaf is closed.

## 4. Issue (minor)

§2, the sentence beginning “Thus it also has index four in \(\Gamma_N\)”:
replace the appeal to the action on \(w\) by the order comparison in §3
above. Faithfulness of \(P/D\) on \(Q\) uses that sentence. No other step
is false, and no closure depends on a do-not-cite fact.

## 5. Disposition

**Closed (proved, after the one-line repair):**

- EM-ext-res, in full.
- In both EM-ker-conf and EM-ker-mov: every configuration in which the
  involutions of \(N-D\) miss all maximum elementary subgroups, and the
  symmetric configurations for \(M-D\).
- In both kernel cells: the region \(K_0=UW\).

**Still open.** Keep L5’s restrictions (\(L/X\) noncyclic, \(a\ge 4\),
\(4\le p\le 2a\), \(a=4\Rightarrow J_2/X\simeq C_2^3\)), delete EM-ext-res,
and impose (1), (2) whenever \(V_N=UW\), and the §3 square-bound filters.
Each kernel cell then splits into:

- Equal, line: \(a_1(N)=a_1(D)\), some maximum elementary subgroup of \(M\)
  has image of order 2 in \(V\).
- Equal, plane: \(a_1(N)=a_1(D)\), every exterior maximum elementary
  subgroup of \(M\) projects onto \(V\).
- Double: \(a_1(N)=2a_1(D)\), with the trace constraints of §5.

These six rows are necessary conditions, not closures.
