## Mechanical screen

**Verdict: wrong.** Six supplied drivers fail, and the reconstructed search contradicts two empirical claims. Neither candidate is a witness. The draft correctly disclaims a solution.

I ran the supplied GAP files in an isolated copy under this directory (GAP 4.16.1) so that `PrintTo` would not replace the originals. Both `Candidate()` files load silently. `sym_search.g` is a parameterized helper, not a standalone program: without parameters it fails at line 17. Results for the unmodified drivers:

| Driver | Result | Comparison with stored output |
|---|---|---|
| `t0.g`, `s1.g`, `s2.g` | Unbound `WUI` at `sym_search.g:17` | No `DONE`, instead of 5, 348, 252 tested |
| `s3.g`, `s4.g`, `s5.g` | Unbound `OUTTAG` at `sym_search.g:51` on the first improvement | No `DONE`, instead of 378, 269, 470 tested |
| `s6.g`, `s7.g` | 276 tested, best $1+9/14$; 269 tested, best $6/7$ | Both logs and both regenerated candidate files matched byte for byte |

`pwsh -File ...\evolve\evaluate.ps1 <file> 900` returned `valid:false` for both. `cand_s6.g` scored **19**, order 4096, excluded by round 9 Theorem 16: the designed $N'$ is elementary of order 32 and $|N/N'|=32$. `cand_s7.g` scored **77.5**, order 4096, `Case2 d=3 MNmatch=0.5 Gmatch=1.` I also checked actual isomorphisms between the three overgroups for every invariant-matched triple and all four cyclic kernels for each such $N$. The best MN fractions were $9/14$ (s6) and $7/14$ (s7), with the stated separating invariants. In s7 there are no involutions outside each such $N$; in s6 each of the three outer cosets contains 64 involutions and there are 1,024 commuting pairs between the first two. A split Klein-four complement alone does not imply the full F1 hypotheses.

**Independent small-group test.** `verify_1.g` passed the conclusions of Lemmas 1–4 and the fixed/moved kernel and abelian-intersection assertions of Lemma 5. I ran the default range and, in four separate GAP processes, `VRanges:=[[256,lo,hi]];; Read("verify_1.g");` with inclusive ranges 1–1200, 1201–6000, 6001–12500, 12501–56092. No range timed out.

| Order | SmallGroups IDs covered | Qualifying marked triple orbits per twist | All six twist labels |
|---:|---:|---:|---:|
| 16 | 14 | 1 | 6 |
| 32 | 51 | 3 | 18 |
| 64 | 267 | 8 | 48 |
| 128 | 2,328 | 20 | 120 |
| 256 | 56,092 | 84 | 504 |

These are 696 labeled cases, not distinct groups. A qualifying group has rank three (the two maps jointly surject, and three elements generate), a cyclic quotient of order four, exponent-2 class at most four and automorphism group order divisible by three. For each such group the script uses successive stabilizers in $\operatorname{Aut}(P)$ to enumerate generating triples up to automorphism, requiring a transporter $a\mapsto b,\ b\mapsto(ab)^{-1}$ and testing each allowed image of $u$. It checks both maps and the automorphism by images, the three actual overgroup IDs and cycle, product and quotient, the type of $X$, invariance of $D$, and uniqueness among the four normalized kernels. It tests that abelian $D$ never gives equal kernel IDs. It does **not** assume the lifts are nonsplit.

**Separate reconstruction, not a pass for the original drivers.** `verify_replay_1.ps1` suppresses candidate writes and instruments the search in memory. Using $w=1$ without a twist draw and `Random([2..5])` for s1/s2 reproduces their historical traces, unlike the current `Random([2..6])`. All six reconstructed runs match the stored `Q`, `nosigma`, best, full-cheap and `DONE` records. This recovers the reported best rows and 1,993 comparisons, not a certificate of 1,993 distinct markings. Independent checked maps on all 1,993 final groups were automorphisms.

| Run | Parent symmetry checks | First separator: abelianization | Then centre order | Then lower central series |
|---|---:|---:|---:|---:|
| s1 | 212 | 348 | 0 | 0 |
| s2 | 151 | 248 | 2 | 2 |
| s3 | 243 | 366 | 12 | 0 |
| s4 | 179 | 241 | 28 | 0 |
| s5 | 298 | 470 | 0 | 0 |
| s6 | 184 | 246 | 29 | 1 |
| Total | 1,267 | 1,919 | 71 | 3 |

## Numbered issues

1. **Blocking — reproducibility, lines 9–10 and 71–84.** The six unmodified failures above determine the verdict under the requested rule. Restore versioned defaults and the historical random-draw schedule or publish new traces. The helper's usage comment omits both required globals.

2. **Major — false separator attribution, lines 94–98.** The s2 tags `[[8,2,14,25,15,24,4],4,1]` and `[[8,2,14,25,15,24,4],4,3]` both have abelianization $C_2^3\times C_4$ and centre order 16 on both sides, but lower central orders $(1024,32,2,1)$ versus $(1024,32,4,1)$. Their exponents also differ, 4 versus 8. Thus “s6 only” is false; s6 is the only *full cheap match*. Only **86 of 1,919** unequal abelianizations have both higher rank and smaller exponent on the $N$ side (29, 16, 19, 0, 21, 1 by run), not a typical split. The two subgroup formulas in line 97 are correct; they do not imply the empirical characterization.

3. **Major — symmetry on quotients, lines 17–23 and `sym_search.g:25–31,63–79`.** Of 3,200 parent trials only 1,267 reached the symmetry check; ten failed. The original checks the parent, not the final automorphism. The span of $g,\sigma g,\sigma^2g$ is not justified as invariant merely because the action *modulo* $N$ has order three. Check $\sigma^3g\in L$ before reduction or close the full orbit, and use checked maps downstairs. The replay verifies the final maps in this sample, not the general reduction rule.

4. **Minor — search protocol, lines 71–75.** After deduplication 149 of the 3,200 recorded sets have fewer than four words; some have only two. These are three-image lists, not necessarily full $\sigma$-orbits. State the per-run twist pools. At `sym_search.g:43–48` full invariants were computed on the single cheap match; `IsomorphismGroups(M,N)` was only reached on a full 14/14 match, hence never in these runs.

5. **Minor — Lemma 1, line 28.** $a^2b^2$ is a *product* of squares, not necessarily a square. For example take $a,b,u$ of order four, $u$ central, $[a,b]$ a central involution and no further relations. The squares are $1,a^2,b^2,a^2b^2[a,b]$. GAP gives `SmallGroup(128,164)` even after adding the two translates of the relations for $w=a^2b^2$ and taking the class-3 2-quotient. Membership in $\Phi(P)$ suffices.

6. **Minor — Lemma 5, lines 62–65, 102–103.** “Not covered as a family” is valid; “every instance is non-standard” is not. With commuting $a,b$ of order two, $u$ central of order four and $w=1$, one obtains the split model with $D=1$. Conversely, a *nonabelian* member cannot have standard commuting lifts of all three quotient generators: $d(P)=3$ gives $D\le\Phi(P)$ since $P/D$ has rank three. Such lifts would generate $P$ by the Frattini criterion, making it abelian. This provides the missing scope argument for nonabelian instances. Round 9's Theorem 5 also addresses certain twists; nonstandard lifts alone do not check its hypotheses.

7. **Major — false proposed actions, lines 105–109.** On $Q_8\times C_4$ take $a=i,b=j,u$ the cyclic generator and $w=[a,b]=-1$. Then $\sigma$ has order six, with $\sigma^3(u)=-u$ in multiplicative quaternion notation, moving $u$ even modulo $N'$ since $N=Z(Q_8)\times C_4$ is abelian. GAP confirms `SmallGroup(32,26)`. So $V\rtimes\langle\sigma\rangle$ need not be $A_4$. For a putative witness use the order-three part instead: the action on $P/\Phi(P)$ has order three and the kernel of the Frattini action in $\operatorname{Aut}(P)$ is a 2-group, so a suitable 2-power of $\sigma$ has order three and still cycles. Round 8 gives faithfulness of $V$ only under witness hypotheses. Also, replacing $u$ by $u^{-1}$ cannot move $D$: $\nu\sigma=A\nu$ and $\varphi\sigma=-\varphi+2(\nu_1+\nu_2)$ on the generators, so the kernel on $N$ is unchanged. The claimed orbit length two is actually one.

## Independent lemma checks

- **Lemma 1:** The conclusion is correct after the wording correction in issue 5. Every $w$ maps to zero under $\nu$, and the induced matrix sends $e_1\to e_2\to e_1+e_2\to e_1$.
- **Lemma 2:** Correct. The joint map contains $(1,0),(0,e_2),(0,e_1)$ from $u,b,au^2$ respectively, with kernel $D$.
- **Lemma 3:** Correct. Alternatively, if $\bar a$ has order $2^k$, so does $\bar b$. The equivariant map $(\mathbb Z/2^k)^2\to X$ sending the basis to these elements has zero kernel: a nonzero kernel would meet the order-two layer nontrivially and contain that whole irreducible layer, contradicting the order of $\bar a$. Surjectivity of $\nu$ ensures $k\ge1$.
- **Lemma 4:** Correct. More directly, $\varphi(w)=0$ and $\varphi\sigma=\varphi+2(\nu_1+\nu_2)$, so $\varphi\sigma|_N=\varphi|_N$. This also treats $w=1$.
- **Lemma 5:** The fixed/moved and abelian-intersection conclusions are correct. Explicitly $\varphi_0=\varphi-2\nu_1$ is a homomorphism fixed by $\sigma$. The four normalized quotient maps are $\varphi_0+2\ell\nu$ for linear forms $\ell$ on $C_2^2$; the three nonzero forms cycle. Thus $M$ moves. Round 5 YES `review_2.md`, additional theorem, applies because $MN=P$, $\sigma$ cycles and stabilizes $D$, and a witness would have $M\cong N$. Round 7 YES Lemma 3 requires the fixed kernel. See issue 6 for the qualification concerning round 9.

No witness or general family exclusion follows.
