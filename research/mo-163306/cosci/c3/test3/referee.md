# H8 referee report — accept the second-centre bound, not the cyclic corollary

The marked class-two parent admits no central cover with isomorphic full preimages and equal overgroup third terms. That comparison is correct, but the written argument skips the product-square step that carries arbitrary coefficients, so the claim is minor rather than clean. Independently, every witness has \(Z_2(P)\le K\cap N\). The class-three cyclic corollary is not proved: trilinearity does not give \(\exp\gamma_3\mid 2\). No new candidate exists. The problem is not settled.

## Mechanical screen

Replayed from `research/mo-163306` through the bundled GAP, `timeout`, and `cygpath`. Logs are in `referee/`. No author script asserted. There is no `Candidate()` under `cosci/c3/test3`, so `evolve/evaluate.ps1` was not applicable. The cited `aletheia/r9_yes/cand_R53066.eval` score is 87.142857, not a witness.

| Script | Result |
|---|---|
| `gen2/ranks.g` via `screen.g` | \(H^2\) dimension 21; triple ranks \((11,7,6,8,2)\); orbit sums \((7,3,6,6,2)\); three invariant classes of ranks \((3,2,2,2,1)\) |
| `parent.g` | Generators \(f_5,f_6,f_4,f_2f_3,f_1\) and \(c,d,w,u,v,r\) as claimed |
| `screen.g` | Fixed class-two restrictions dimensions 7 and 3; 128 and 8 extensions; centres \(\{32,64\}\) against \(\{128\}\); common types all 0. Full 21-dimensional space overlaps |
| `tensors.g` | Moving space dimension 4; five planes have M first-slot ranks 3,4,4,4,4; 124 squares inside derived, 4 with abelianization containing an 8 |
| `slices.g` | Seven rank-2 radicals, four with zero N-kernel, three with a permuting nonzero kernel; three rank-3 square-survivors |
| `universal.g` | Jacobi/square upper bound 11, attained |
| `check.g` | Groups after the cut: 14,51,266,51,51,40. Elementary tests 4383, cyclic tests 1616, nontrivial escapes 728 and 320 |
| `triplecheck.g` | Case-2 markings \(352+352+352+12368=13424\); equal second centres 7808; maximal N first-slot rank 1136; abelian M second centre 800. Seed and both kernels passed `eq` |
| `linearcheck.g` | 4096 column models, 42 of V type, 434 b-line with \(c\) killed; 64 quadratic maps, 8 exterior roots, 8 nonsymmetric bilinear cases |
| `radicals.g` | Printed the radical census and exited 0 |

`base.g` reprints the rank banner before the later scripts. That is the library, not a second construction.

## Independent checks

`referee/squares.g` on the marked parent: \(\exp M=\exp N=\exp B=4\), centres elementary of orders 32 and 64, \(B^{\mathrm{ab}}\cong C_4\times C_2^4\), \(M^4=1\), and \(w\notin M'\). All eight vectors with \(a\)-coordinate 1 square to \(w\) modulo \(M'\). Every element of \(Z(N)\) squares into \(N'\).

`referee/c4ext.g` builds the split extension by \(C_4\) and the central products folding \(w\) and \(c\). In each valid case the full preimages are nonisomorphic and \(|Z(Y_N)|=2|Z(Y_M)|\), with equal trivial third terms on the three overgroups. Folding \(r=t^2\), which does not lie in \(M\), makes the kernel miss \(M\) and the centre orders agree at 128. That control shows the full-preimage hypothesis is necessary. It is not a counterexample.

`referee/exprobe.g` and `exprobe2.g` ask `nq` for a class-three quotient with a formal order-4 triple. Both quotients have \(\exp\gamma_3=2\). `referee/expid.g` scans all 21325 class-three groups of order 256: 4667 have abelianization \(C_4\times C_2^{d-1}\) with \(d\le 5\), and none violates \(\exp\gamma_3\mid 2\), \(\exp P'\mid 4\), or \(P^4\le Z(P)\). An earlier elementwise scan at orders 64 and 128 likewise found no failure; its order-256 run was cut by `timeout` and is not evidence. Small groups do not prove the exponent bound.

## Claim audit

* **H8.1 — accept.** `screen.g` reproduces dimensions 7 and 3, counts 128 and 8, and disjoint centre orders. The 21-dimensional overlap is also as stated, so the fixed-class restriction is essential to that computation.

* **H8.2 — minor.** The theorem is right for an arbitrary central kernel in a finite 2-group over this marked parent. Parent data, the index comparison, the \(x,y\)-plane alternative, the calculation that the chosen \(x\) centralizes \([b,t]\) and hence lies in \(Z_2(P^*)\), and the final centre-order comparison all reconstruct. Full preimages contain \(L\), so the kernel orders agree, and \(|Z(N)|=2|Z(M)|\) is then strict. Two written defects keep this off accept. The opening sentence says weight-three commutators have exponent two; that is false for a general central \(L\) and is not implied by squares of lifted commutators landing in \(L\). It is unused. The load-bearing inclusion, that every lift of \(Z(N)\) squares into \((N^*)'(N^*)^4 Z(N^*)^2\), is written only for the commutator lifts \([b,x]\) and \([b,y]\). The general element needs the class-at-most-three expansion \((xy)^2=x^2 y^2[y,x][[y,x],y]\), the observation that \(t^4\) is a fourth power, and \(L^2\le Z(N^*)^2\). Those lines are standard and check out, including against the \(C_4\) extensions above, but they are the step that removes the elementary hypothesis and they are not on the page. The phrases about centralizing \(a^2\) and about all triples involving \(x\) are similarly one identity short; both fill without a new hypothesis.

* **H8.3 — accept.** New relative to Round 6, which only has \(Z(P)\le N\). If \(x\notin N\) and \([[x,P],P]\le\gamma_3(N)\), then \(x\) is second-central modulo \(\gamma_3(N)\). The three-subgroup lemma gives \([P',x]=1\) once \([x,P,P]=1\), so adjoining \(x\) to \(N\) does not raise the class. The resulting overgroup is one of the three intermediate groups. Isomorphism equalizes third-term orders, inclusion gives the other two, and adjoining \(x\) to either forces \(\gamma_3(P)=\gamma_3(N)=\gamma_3(M)\). The quotient by that characteristic subgroup is a class-at-most-two witness, forbidden by the accepted r8 Theorem 21. The symmetric argument with the cyclic quotient puts the other brace group inside \(K\). Thus \(Z_2(P)\le K\cap N\). The later sentence that inducts by factoring the centre is not needed for this claim and is not a complete induction: \(Z(P)\le K\cap N\) need not lie in \(M\), so \(P/Z(P)\) need not have isomorphic kernels. The same adjoining argument, quotienting by \(\gamma_{i+1}(N)\) rather than by the centre, does give the higher inclusion for a minimum-order witness. That strengthening is not part of H8.3 as stated.

* **H8.4 — major.** The global corollary is not proved. It invokes r8 Lemma 20 with \(e=4\) and \(X=P'\), which needs \(\exp P'\mid 4\) and \(\exp\gamma_3\mid 2\). The written reason is that triples are trilinear on \(P^{\mathrm{ab}}\). In class three, \([[x,y],z]^2=[[x^2,y],z]\). An order-2 direction therefore contributes an involution, and the class-two quotient \(P/\gamma_3(P)\) does have elementary derived group because \(P^{\mathrm{ab}}\cong C_4\times C_2^{d-1}\). The \(t\)-direction only gives \([[t,y],z]^4=[[t^4,y],z]=1\). So the argument yields \(\exp\gamma_3\mid 4\), not 2, and does not put \(P^4\) in the centre. Without that, \(L=\gamma_3(P)P^4\) need not be a central class-two kernel, and Lemma 20 does not supply the exterior involution. The order-256 census and the `nq` probes are consistent with the missing bound and do not prove it. The rank-five family is a separate conditional theorem. Its reduction step has the same exponent gap, and the later case split was not re-certified as a substitute. The statement is not known to be false.

* **H8.5 — accept.** The 13424, 7808, 1136, 800 and 4096 figures reproduce, as do the `check.g` totals. These are local and small-group checks, not a census of witnesses.

* **H8.6 — accept.** No new `.g` defines `Candidate()`. The sibling search is excluded by the marked-parent theorem, not by a global disproof. The dead-end label matches the report's own last paragraph.

## Not settled

No witness or disproof of the original problem follows. H8.2 is tied to the marked R53066 class-two parent. H8.3 does not exclude a witness, and H8.4's class-three range \(d\le 5\) remains open.
