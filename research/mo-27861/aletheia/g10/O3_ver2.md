# O3 — verifier report 2 (independent, on `O3_rev.md`)

**Verdict: correct.** Every proof step in `O3_rev.md` checks out line by line, and the repairs asked for in
`O3_ver1.md` (findings 1, 2, 3, 4 and 6) are now in the text. All published computations reproduce byte for byte.
Three new counter-checks found nothing against the claim:

- an independent census extraction;
- a "theory-light" return test that uses only (F1) and the hypothesis, not §§1–4;
- a brute-force lemma sweep over orders up to 300 (excluding 256), including 64, 128 and 192.

Only cosmetic or documentation points remain.

## Step-by-step audit

- **F1–F4.** Correct. F3 now gives the injectivity reason properly: if $g f(g)=1$, then $g\in Z$, so $f(g)=1$ and
  $g=1$. The composition $\alpha_f\alpha_h=\alpha_{fh}$ holds because $f$ kills $Z$. F2 holds because
  $\alpha c_g\alpha^{-1}=c_{\alpha(g)}$.
- **F5.** The citation is correct: W. Gaschütz, J. Algebra 4 (1966) 1–2. The theorem gives an outer automorphism of
  $p$-power order, which is more than is needed.
- **§1.** Correct. $Z(\operatorname{Aut}K)\cong Z(L)$ has prime order $r$, so its restriction to $Z(K)$ is either
  injective, giving $r\mid q-1$, or trivial. In the trivial case it lies in $V_K$, an elementary abelian $q$-group, so
  $r=q$. Applying the same argument to $L$ makes distinct primes impossible. The case $q=2$ is covered.
- **§2.** Correct. The restriction image is a quotient of $\operatorname{Out}(G)$, whose order divides $p^2$, and it
  embeds in $C_{p-1}$, so it is trivial. The conjugation formula $\gamma\alpha_f\gamma^{-1}=\alpha_{f\circ\gamma^{-1}}$
  uses that $\gamma$ fixes $Z$ pointwise, and that is proved just before it. The identity
  $Z(\operatorname{Aut}G)=V_G^{\operatorname{Out}G}$ is now fully proved. This was the gap in finding 2 of `O3_ver1.md`.
- **§3.** Correct. The parametrisation is now proved in both directions, which closes finding 1 of `O3_ver1.md`.
  - The step "$p(p-1)$ divides a divisor of $p^2$" correctly forces $p=2$ and an outer order of 2 or 4. It also rules
    out outer order 1, since $p\nmid 1$.
  - Outer order 2: $\operatorname{Aut}G\cong H\times C_2\cong G$. This contradicts $K\not\cong L$ whichever member $G$
    is: if $G=L$, then $K\cong\operatorname{Aut}L\cong L$.
  - Outer order 4: the forward reference to §4 is not circular, because §4 uses only §2 and F1–F6.
- **§4.** Correct.
  - $\operatorname{Aut}K=\operatorname{Inn}K$ gives $L\cong K/Z$ and $Z_2(K)/Z(K)\cong C_p$.
  - Non-nilpotence follows from F6 plus Gaschütz. $K$ is nonabelian because $K/Z\cong L\neq1$.
  - $V_K\cong\operatorname{Hom}(K/K'Z,C_p)\cong\operatorname{Hom}(L/L',C_p)$, and it has order $p$.
  - $V_L\le\operatorname{Hom}(L,C_p)$ has a fixed part of order $p$. Therefore $V_L=\operatorname{Hom}(L,C_p)$, which
    gives $Z(L)\le N$ and $\operatorname{Aut}_{c,Z}(L)=Z(\operatorname{Aut}L)$.
  - The "$p-1$ surjections, one kernel" wording is correct.
- **§5.** This section only records constraints. It is correct.
- **§6.** The case split is exhaustive. The partner's order is $n|\operatorname{Out}G|/p\in\{n/p,n,pn\}$. When the
  partner has order at most 511, both members lie in the census. Otherwise $G$ is the $L$ of §4, which means
  $|\operatorname{Aut}G|=pn$, a case the 555-row gap list covers completely. The return test runs unfiltered on all
  164 prime-centre rows.

## Findings

1. **(cosmetic) The (1,p²) shape is untestable on small groups.** My sweep (T4) found **no** non-cyclic group with
   prime centre and $\operatorname{Out}=1$ among orders up to 300 (excluding 256; 64, 128 and 192 included). So the
   §4 statements about $K$ rest on the proof alone. The proof is sound, but the "sanity checks" give them no empirical
   support. Worth noting in the text.
2. **(cosmetic) My "split-centre" test flagged 19 groups, but none of them is a counterexample.** Examples are
   (60,12), (68,4), (192,1000), (200,49) and (300,27). Each has a complemented prime centre, a nontrivial
   $\operatorname{Hom}(H,C_p)$, and $|\operatorname{Out}|\in\{8,16,32\}$, a power of $p$ that does not divide $p^2$.
   §3 only claims $|\operatorname{Out}|\in\{2,4\}$ under $|\operatorname{Out}|\mid p^2$, and every in-scope case
   passes. That makes 21 groups with $|\operatorname{Out}|\in\{2,4\}$; those with $|\operatorname{Out}|=2$ all have
   $\operatorname{IdGroup}(\operatorname{Aut}G)=\operatorname{IdGroup}(G)$. These flags are an artefact of my test
   being stricter than the theorem. The proof's use of "$p(p-1)$ divides a divisor of $p^2$" is right.
3. **(cosmetic/documentation) The corollary trusts the census.** The corollary trusts about 92,804 GAP
   `AutomorphismGroup` orders and the IdGroup edges, as the text already says. My spot check re-verified 400 randomly
   sampled census orders (seed 27861; 150 of order 256 or 384 and 250 of other orders): **0 mismatches**
   (`O3_ver2_sample.out`).
4. **(cosmetic) Rerunning `O3_rev_extract.py` and `O3_rev_check.g` overwrites the recorded outputs.** This is
   harmless, but reproducers should copy them first. I reran under renamed outputs instead.
5. **(no issue) Reproduction.**
   - `O3_ver2_rerun.out` (a verbatim rerun of `O3_rev_check.g`) matches `O3_rev_check.out` line for line after the
     version header: `gap=555 primeZ=164 primeZ_flag0=5 partnerZ=46 both=27 orderReturns=0`. The four sanity lines
     also match, including 384,569 with one kernel, $Z\le N$ and $|Z_2/Z|=2$.
   - The table of 27 groups, together with their $|\operatorname{Aut}^2|$ values, matches exactly, as re-parsed from
     my rerun.
   - Over the 164 rows the smallest ratio $|\operatorname{Aut}^2G|/|G|$ is 2.0.
6. **(no issue) Independent extraction.** `O3_ver2_extract.py` was written separately. It gives:
   - 92,804 rows, no duplicates, none missing against `nr_*.txt`;
   - flags ok 4,099, cyc 511, zl 721, big 87,473;
   - no `big` row with $|\operatorname{Aut}|\le511$;
   - every edge of order at most 511 has a valid target;
   - no mutual 2-cycle, and no nontrivial cycle of any length (full functional-graph cycle search);
   - exactly the 10 known fixed points;
   - a gap list identical to `O3_rev_gap.txt` (555 rows);
   - only one prime drop, (336,210).
7. **(no issue) Theory-light return test (`O3_ver2_light_*.out`).** This test uses only (F1) and "both centres
   prime" (not necessarily equal), not §§1–4.
   - If $\operatorname{Aut}^2G\cong G$ with the partner $A=\operatorname{Aut}G$ of order greater than 511, then
     $|A|\le|Z(A)|\cdot n$.
   - Candidates are rows with $511<|\operatorname{Aut}G|\le n\cdot P(|\operatorname{Aut}G|)$, where $P$ is the
     largest prime factor. There are 2,271 such rows.
   - In GAP, 843 of them have prime centre, 326 also have $|Z(\operatorname{Aut}G)|$ prime, and 60 satisfy
     $|A|\le|Z(A)|n$. Three of those 60 have $q\ne r$.
   - **No order return.** The smallest ratio $|\operatorname{Aut}^2|/n$ is 4/3.
   - This confirms the corollary independently of the structure theorem.
8. **(no issue) Lemma sweep (`O3_ver2_lem_{a,b,c,d}.out`).** Orders 1–300, excluding 256, with 64, 128 and 192
   included; 1,455 non-cyclic prime-centre groups:
   - §1 alternative ($r=p$ or $r\mid p-1$): 618 tests, 0 failures.
   - §2, $\operatorname{Out}$ a $p$-group implies $\operatorname{Aut}$ fixes $Z$ pointwise: 771 tests, 0 failures.
   - §2 fixed-space identity $|Z(\operatorname{Aut}G)|=p^{\operatorname{rank}_p(G/M)}$: 771 tests, 0 failures.
   - §3 order formula $|\operatorname{Out}G|=|\operatorname{Out}H|\,|\operatorname{Hom}(H,C_p)|\,(p-1)$ for complemented
     centres: 282 tests, 0 failures. This is detected via $Z\not\le G'G^p$.
   - §3 conclusion in scope: 0 failures (see finding 2).
   - One test was wrong in my own harness: requiring $\operatorname{Aut}G\cong G$ whenever $|\operatorname{Out}|=2$,
     even when $\operatorname{Hom}(H,C_p)=1$. For example $C_2\times A_4$ has $\operatorname{Out}=2$ from
     $\operatorname{Out}(A_4)$. I corrected the test to require $V_G\ne1$, as the proof does.

## Novelty

This is not in the background list. The background has $\prod|\operatorname{Out}|=\prod|Z|$ and the $Z(K)=C_2$ lift
lemma. O3 generalises the latter's conclusion $Z_2(K)>Z(K)$ to any prime, in the (1,p²) shape. The argument is
elementary, but I know of no literature statement of it. The computational corollary strengthens the census from
"all members ≤ 511" to "some member ≤ 511" for prime-centre 2-cycles.

## Files

`O3_ver2_extract.py`, `O3_ver2_gap.txt`, `O3_ver2_light_{0..3}.{txt,g,out}`, `O3_ver2_rerun.{g,out}`,
`O3_ver2_lemlib.g`, `O3_ver2_lem_{a,b,c,d}.{g,out}`, `O3_ver2_sample.{txt,g,out}`.
