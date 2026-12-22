# S1 — verifier report 1 (independent, sceptical)

Target: `S1_gen.md`. Dependencies read: O1, O2 §2 (1), O5, O7 §§1–2, P3 claim, D1(c), N1f(g) and N1f verifier finding 9, and the g15 screen.

## Verdict: **correct**

The theorem is proved, given the cited prior theorems. The new twisted minimum bound and the promotion of the 18432 equality obstruction both check out. No counterexample turned up in the re-run or in the independent searches below. The screen tests the computable steps it claims to test; it is not a certificate of the group-theoretic steps, and the writeup does not pretend otherwise.

## Findings

1. **(cosmetic) §4, the jump “hence \(r=2\), \(n\le5\)”.** For \(r\ge3\), (8) does give \(q\ge2+4+5=11\). The \(n\le5\) half is the missing companion: with \(r=2\),
   \(q\ge v+n+d+t-2\ge n+5\), so \(n\ge6\) already forces \(q\ge11\). An independent loop over \(q\le10\), \(2\le r\le15\), \(3\le d\le15\) found no tuple satisfying (8) in either excluded range. Twenty tuples satisfy (8); sixteen have \(t<d\) and are exactly the splitting cases; none survive (9) together with the derived-subgroup bounds. `S1_ver1_arith.py`.

2. **(cosmetic) §4, \(D_8\) inversion.** “Squares are central, so each inverts \(c\)” is the right conclusion, but the identity is not written. With \(\zeta=x^2\), \(\eta=y^2\) central and \(c=[x,y]\),
   \(c=\zeta^{-1}\eta^{-1}(xy)^2\) and \(yx=(xy)^{-1}\zeta\eta\), hence \(xcx^{-1}=c^{-1}\). Since the image of \(c\) in \(D_8\) has order 2, \(c^2\) is central, so \(c^{-2}=c^2\) and \(c^4=1\). Conjugates of \(c\) stay in \(\langle c\rangle\), so \(I'=\langle c\rangle\) and \(|I'|\le4\). The \(Q_8\) exclusion is the standard one: \(G/Z(G)\) cannot be \(Q_8\). \(C_8\) is omitted because \(G/Z(G)\) is never nontrivial cyclic; worth one clause. Through order 256, GAP found no counterexample to these derived bounds, no quotient \(Q_8\), and no cyclic central quotient (`S1_ver1_check.out`: `bad=0`, `q8=0`, `cyclic_quotients=0`).

3. **(cosmetic) §4, “since \(a<b\), \(a=1\) and \(b=n-1\)”.** True only because the surviving range is already \(n\in\{3,4\}\). Say so.

4. **(cosmetic) Claim, “without supplying a base”.** Inside case 2, \(|G_i|\ge49152=6\cdot8192\) is correct (\(|K|\ge6\)). The following sentence should not include that product among the bounds that hold for an abstract \(F_T\)-orbit with no base. Section 4’s last paragraph exports only \(|\operatorname{Aut}X|\ge2^{11}\), the uniform \(|X|\) bound, and the maximum inequality. Those three are base-free, as claimed.

5. **(cosmetic) Screen scope.** `S1_screen.g` checks centreless bases through 143, the §5 cocycle, the §4 arithmetic, index-4/8 derived bounds through 128, and local controls including \((8,3)\to(8,3)\) and \((64,31)\to(64,196)\) with second order 4096. It does not search for a cycle, and it does not test the splitting argument. That matches the writeup. The rank-\(<5\) cocycle check is nearly tautological: those relation vectors lie in a coordinate subspace fixed by the order-3 map. The rank-5 swap is the substantive check. Re-ran the screen: `SCREEN PASS`. An independent Python enumeration of all 374 row spaces, both values of \(\varepsilon\), and all \(8^2\) pairs gave counts \(1,31,155,155,31,1\) and zero failures.

6. **(cosmetic) Attribution, not a defect.** Section 5 is the argument of N1f verifier finding 9, already checked there, correctly attributed, and now part of the stated theorem. Official N1f(g) still stops at 9216. This does not make S1 `trivial_or_known`: the twisted bounds \(8192\) and \(49152\) are new, and the one-member table is a new combination.

7. **(cosmetic) §1 supplementary re-proof.** “Inversion does not commute with a shear, contradicting nilpotence” needs the clause that coprime-order elements of a nilpotent group commute. The separation step is also cited from O2/O5, so the table does not rest on this sentence.

No fatal or serious finding. The table arithmetic \(6\cdot8192=49152\), \(72\cdot256=18432\), \(6\cdot3^8=39366\), \(3^8\cdot8=52488\), and \(5^8>18432\) was rechecked. Direct recomputation confirmed \(S_3\) complete, the two named Aut controls, O2 (1) at \(C_2\) on five small nonabelian groups, and no noncyclic \(p\)-group Aut at orders \(9,27,81,25,49,121,169\).

## Independent counter-checks

* Re-ran `S1_screen.g` under `timeout -s KILL 900`. Result: `SCREEN PASS`.
* `S1_ver1_arith.py`: §4 parameter loop and §5 cocycle, as in findings 1 and 5. No survivor, no cocycle failure.
* `S1_ver1_check.g` / `.out`: derived-subgroup and central-quotient scan through order 256, plus the three named controls. The script then stops because `X` is read-only in this GAP session; the printed lines above that error are complete.
* `S1_ver1_check2.g`: shear lower bound on five direct products, and the odd \(p\)-group Aut scan. `SHEAR bad=[ ]`, `ODD bad=[ ]`.
