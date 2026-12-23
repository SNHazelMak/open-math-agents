# Review of r13_no/draft_2.md (verifier, round 13, NO track)

**Verdict: no_proof.** The draft does not claim the main result. It proves neither non-existence nor $|P|\ge16384$, and it gives no witness. Its partial classification at order 8192 is labelled "least witness" and depends on r11 Theorem 18. The mechanical screen found no failure inside any stated hypothesis. On reading I found no false claim, but several long steps remain unverified (Issues 3–5).

## Mechanical screen

1. **Generator scripts rerun.** All 21 `.g` files in `r13_no` were rerun, with output in `verify2/<name>.out`. The files are aut, equal, fixed, forms, frontier, last, layers, local, long, longplane, modules, moving, order64, planes, projection, rankfour, residual, revision, row7, short, smallJ.
   - Every `.err` is empty and no `Error()` was raised.
   - After normalising line endings, 20 of the 21 outputs are byte-identical to the generator's `.out`.
   - `local.g` is the exception. Its internal 145 s cutoff stopped the order-128 row at 923 groups instead of 962, because of machine load. The rows for orders 16, 32 and 64 are identical, and there are no failures.
   - The draft's numerical claims (Lemma 4 table: 99/99/27 classes, passing pairs (32,8),(32,4); the screens quoted in §§1, 7, 12–13) agree with the outputs.
2. **Evaluator.** No file defines `Candidate()`, so `evaluate.ps1` does not apply.
3. **New lemma screen `verify2/vlemmas2.g`.** It runs over every Case-2 configuration $(P,N,M)$ with $M\cong N$. It tests the Lemma 1 / §1 identities, which every later lemma uses:
   - t1: $D'\le J$, $[F,M]\le J$, $[H,N]\le J$
   - t2: $KH=H[F,t]\Phi(F)$
   - t3: $X=H[M,t]$ and $HF=H[D,t]$
   - t4: $X=HF\prod C_v$
   - t5: $C_v=F[N,g_v]$
   - t6: $R(G_v)=[C_v,N]\Phi(C_v)$
   - t7: $E_0(N)=\langle D,t^2\rangle$ and $E_0(G_v)=\langle D,t^2,g_v\rangle$, when $Z$ is elementary and $\exp Y=4$
   - t8: display (1) and $K\le R(G_v)=K[C_v,N]\langle c^2\rangle\le F$, when $Z$ is elementary

   Results:

   | order | configurations | failures |
   |---|---|---|
   | 32 | 32 | 0 |
   | 64 | 296 | 0 |
   | 128 (partial, still running at review time) | — | 0 failures of t1–t7; 56 t8 lines |

   - The t8 lines all come from SmallGroup(128,471), (128,475) and (128,560).
   - `verify2/vdiag.g` diagnoses them. **In every failing case $G_v$ has no involution outside $N$**: there $|R(G_v)|=2$, while $K[C_v,N]\langle c^2\rangle=1$. Every $G_v$ that has an exterior involution passes.
   - Lemma 1 and display (1) are stated under the exterior-involution hypothesis, and witnesses satisfy it. So these are not counterexamples to the draft, but see Issue 2.
4. **Abelian-section screen `verify2/vabelian.g`.** It covers every subgroup $Z$ of index 4 in $Y$ with $Y/Z\cong C_4$, for each candidate type $Y$. It confirms:
   - the $Z$ types claimed in Lemmas 32v–32y;
   - $C_4^3\times C_2$ has no such $Z$ except $C_4^2\times C_2$;
   - $|Z\cap2Y|=2$ for $n=5$;
   - $Z=C_4\times C_2^3$ for $Y=C_4^2\times C_2^3$;
   - $E=\pi(Y[2])$ for $C_8\times C_2^4$.

   There were 0 discrepancies.

There are no mechanical failures within hypotheses.

## Issues

1. **[scope, no_proof] Whole draft.** The draft gives a partial result conditional on r11 Theorem 18 ($|P|\ge8192$, itself conditional). Corollary 33 leaves two families open at order 8192, and the draft says plainly that $|P|\ge16384$ is not proved. Nothing in the draft is a disproof.

2. **[minor] §1, display (1) and the $R(G_v)$ formula of Lemma 1.** The identity $R(G_v)=K[C_v,N]\langle c^2\rangle$ (and $K\le R(G_v)$) is false without an involution in $G_v\setminus N$. Counterexamples are SmallGroup(128,471/475/560) (vdiag). The draft states the hypothesis in Lemma 1, and the proof of Lemma 7 derives exterior involutions for witnesses from counts. But display (1) and later uses such as Lemma 10 ("by Lemma 1, $R(G_v)\le T$") quote the formula without restating the hypothesis. The hypothesis should be repeated at (1), with a pointer to where it is established for witnesses. All later uses are for witnesses, so this does not invalidate any conclusion.

3. **[major-unverified] §5, Lemmas 16–21 (O1).** Lemma 16 is now re-derived with present orders, which addresses review_1 Issue 2. Lemma 21 now uses a calculation quotient without descent, which partly addresses review_1 Issue 3. However:
   - Lemma 18 rests on a "fixed-functional observation" that is stated, not proved, for the order-8192 layer.
   - Lemma 20 imports the shape of r9 Lemma 13 for the commutator matrix.

   I could not check these line by line within budget. No local model realises the hypotheses below order 8192, so they are not screened either.

4. **[major-unverified] §7 Lemma 31 and §12 Lemmas 32m–32s.** The long case uses a "long line test" whose hypotheses are listed: plane, lift and square data, kernel isomorphism, $T=JK$, $|K|=2$, $K\cap J=1$. The draft says this test does not need isomorphic overgroups. Two steps in it are asserted without full detail:
   - "these commutators normally generate $H$";
   - "for fixed good $v$ these $d$ generate $D$".

   The short case $m=4$ also depends on the claim that the three logarithmic orders sum to 2 or 4 (two lines from the mixed rank-one test). This needs the rank-one form $p(d)\mu(m_v)$ or $\mu(d)\ell(m_v)$ to have exactly two nonzero columns, which holds only if $\mu$ (respectively $\ell$) is nonzero on $V$. The draft does not state this explicitly. It follows from spanning, but should be said. I checked Lemma 32s.2 and Lemma 32s.4 completely (see below); the rest of 32m–32s.3 is plausible but not fully checked.

5. **[minor] §1 "Module split" (size-independent).** This replaces the r11 module tables, which addresses review_1 Issue 4. Its exhaustiveness rests on short linear-algebra steps. They are screened only on the local modules in `revision.g` and `modules.g`, which pass. Lemma 30 depends on it, through "regular basis $tB,a,b,h$ and fixed complement $c$". I read Lemma 30's table (2) and checked several entries:
   - $D_i(f_j)=w+k+u_i$ (by substituting $t\to t+a_i$, $a_j\to a_j+h$);
   - $D_i(z)=r_i$ and $D_i(r_j)=u$.

   These are consistent. The rest was not re-derived.

6. **[minor] Screens are local models only.** As the draft admits, no witness exists below order 8192, so the GAP scripts test local identities and module statements, never the full hypotheses of the order-8192 lemmas. My t1–t8 screen likewise covers only the general Lemma 1 identities.

7. **[minor] §4 Lemma 12, last line.** "$Z(G_v)=Z(N)^{m_v}$" should read $|Z(G_v)|=|C_{Z(N)}(m_v)|$, given $C_P(N)=Z(N)$. The intended counting (orders 32, 16, 16 by the displayed formula) is correct with this reading. The same notation is used in Lemma 14.

## Checked and found correct

- Lemma 1 identities t1–t7 for all configurations of order 32 and 64, and those reached at order 128; t8 under its involution hypothesis.
- Lemma 4: screened by `aut.g` (rerun identical) and by review_1's vlemma4 through order 256.
- Theorem 3 (O2c/O3b), as accepted by review_1. I re-read it and found no gap.
- Theorem 6, as accepted by review_1.
- The abelian-section claims of Lemmas 32v and 32y (vabelian).
- Lemma 32s.2: the short-case orders 4, 8, 8 for $r=1$, and the $r=2$ descent $H[2]=F[2]=J=\Phi(X_0)$.
- Lemma 32s.4: both branches, including the inversion computation for $m_v$.
- Theorem 32u: the counting core (sum $3c$, first count 3).
- Lemma 32w: the identity $2a_v=-\eta_v^2(tF)$ and its use.
- Lemma 32y: the rank-one common-image-line argument, and the $C_8\times C_2^4$ exponent argument.
- Lemma 9: the nonsingular-form count ($2(2^{m-2}-1)$ versus 0 or 4) that excludes $m=4$.

## What remains open at order 8192 (least witness)

These items are taken from Corollary 33, together with the unverified steps above.

1. **O2a, long case only.** Rows 1–6 and 8, with:
   - $H,F$ elementary of order 32 and $[H,F]=1$;
   - $t^4=1$, $|J|=8$, $m=3$;
   - the residual conditions of Lemma 32s.4.
2. **O5-3 with $|J|=4$.** $F\in\{C_4\times C_2^2,\ C_2^4\}$, $Q$ a fixed elementary plane, and $Y\in\{C_4\times C_2^5,\ C_4^2\times C_2^3,\ C_8\times C_2^4\}$.
3. **Classes closed by the draft but not fully verified here:**
   - O1 (Lemmas 16–21; Issue 3);
   - the long line test and short $m=4$ case of Lemma 31 / 32m–32s.3 (Issue 4);
   - O2b (Lemma 30, via the Module split; Issue 5).

   O3 and O4 (Theorem 15) were read. Lemmas 7–14 contain no error I could find, but not every computation was redone.
