# Mechanical screen

**Verdict: wrong.** The searches reproduce and the numbered mathematical statements survive, but the claimed closure of the relator lists and the summary about realizable kernel classes fail. No witness was found. Below I also give a separate obstruction to the entire rank-three K-moved branch at order 4096.

**Replay.** I ran all 23 pre-existing `.g` files with GAP 4.16.1: `t0`, `s1`–`s11` (thereby executing both parameterized `sym_search*` files), all six `Candidate()` constructors, both `propA*` checks, and `verify_1.g`. I replayed the drivers on copies to avoid overwriting candidates. All twelve outputs matched `rerun_*.out` byte for byte; the designated trace lines matched the eight original outputs, not the entire old files. All six regenerated candidate hashes matched. The global-variable warnings were nonfatal. `propA_small` reproduced 595 groups, 86 with multiple $K$, 12,592 pairs, zero violations; `propA_check` gave four cyclic kernels, seven Klein kernels and just one $K,D$ on `cand_s7`. `verify_1` reproduced 1, 3, 8, 20 orbits per twist through order 128 with its class filter.

| Runs | Tested | First separator: abelianization / centre order / lower central orders | Size filter at 4096 |
|---|---:|---:|---:|
| s1–s6 | 1,993 | 1,919 / 71 / 3 | 89 |
| s8–s9 | 697 | 655 / 42 / 0 | 41 |
| s10–s11 | 274 | 274 / 0 / 0 | 1 |
| Total excluding t0 and the duplicate s7 | 2,964 | 2,848 / 113 / 3 | 131 |

All 3,238 final automorphisms passed counting t0 and s7; all 274 K-moved rows moved $D$. The 3 LCS separators were two in s2 and one in s6; only the latter matched all seven cheap invariants (then 9/14). The 86 higher-rank, lower-exponent cases split 29, 16, 19, 0, 21, 1. There were 149 short relator sets among 3,200. These are trial counts, not counts of distinct groups.

**Evaluator.** I ran `pwsh -File ...\evolve\evaluate.ps1 <candidate> 900` separately for every constructor. All returned `valid:false`. The evaluator scores the group over possible markings; its summary need not describe the generator's marking.

| Candidate | Order | Score | Check on the selected marking or ambient group |
|---|---:|---:|---|
| s6 | 4096 | 19 | Elementary $N'$ of order 32; LCS orders $(1024,32,2,1)$ versus $(1024,32,4,1)$. |
| s7 | 4096 | 77.5 | $M^{ab}=C_2^2\times C_4^2$, $N^{ab}=C_2^4\times C_4$; evaluator MN 0.5, G 1. |
| s8 | 8192 | 77.5 | Same abelianization mismatch and evaluator fractions. |
| s9 | 4096 | 19 | Elementary $N'$ of order 32; centre orders 16 versus 8. |
| s10 | 4096 | 20 | Ambient class 2, rank 3. |
| s11 | 8192 | 19 | Marked derived orders 16 versus 4, abelianizations $C_2^2\times C_4\times C_8$ versus $C_2^6\times C_8$. The evaluator's “only ... $|N'|=2$” message is not true of this marking; `evaluate.g` lines 114–131 preserve the first score-19 explanation on ties. |

**Independent small-group screen.** `verify_2.g` scanned all 16–128 groups and order-256 IDs 1–10000 in blocks of 600 through 6600, then 6601–10000. A separate `AbelianInvariants` pass over all 56,092 order-256 IDs found exactly 4,539 rank-three groups with a cyclic order-four quotient, all in that prefix. No class cutoff was used. For each such group the script enumerated cyclic kernels in the abelianization, all complementary Klein kernels, and checked Proposition A including recovery of $K$ from the squares landing in $D$. For B it tested that the centralizer of each noncentral involution outside $\Phi$ cannot generate modulo $\Phi$ and that two independent central directions force an abelian group.

For the marked family I used successive stabilizers of $a,b$ in $\operatorname{Aut}(P)$ acting on elements, retaining generating triples up to automorphism with a transporter for the specified images. Each feasible triple was tested by actual homomorphisms, overgroup IDs, products and quotients, the type of $X$, complement orbits, $D$ orbits and the order-three part. Each of the first six twists gave the following counts **per twist**; I also tested $u\mapsto u^{-1}$ separately.

| Order | Groups | Case 2 pairs | $\alpha=2$ | $\alpha=1$ | $\alpha=3$ |
|---|---:|---:|---:|---:|---:|
| 16 | 1 | 16 | 1 | 0 | 0 |
| 32 | 9 | 176 | 3 | 0 | 0 |
| 64 | 66 | 1,408 | 8 | 1 | 1 |
| 128 | 520 | 11,008 | 22 | 3 | 3 |
| 256 | 4,539 | 103,888 | 87 | 12 | 12 |

No marked pair had equal kernel IDs, so C(ii) was vacuous on actual witnesses. On the stronger test replacing the witness assumption by faithful action, the induced permutation group on $N/N'$ was `SmallGroup(12,3)` in all 898 qualifying triple/twist tests (including inversion, before requiring a cyclic marking). The extra `FamilyOnly:=true;; MovedOnly:=true;;` run checked all 220 odd-marked cases including inversion: all had the three independent $D$-characters discussed below, all 220 had abelian $D$ and abelian $\Phi$, and all 164 with trivial order-three action on $P'/N'$ had $M'=P'$. The additional assertions in the **summary** fail in `verify_2_classes.g`; see issues 1–3.

## Numbered issues

1. **Major — lines 216–217: complementary planes are not necessarily classes of cyclic kernels.** The precise Corollary A′ at lines 104–110 is true. Its stronger summary is false if classes mean $K=M\Phi$ realized by $C_4$-kernels. In $P=Q_8\times C_4$ (`SmallGroup(32,26)`), take quaternion generators $a,b$, central $u$ generating $C_4$, $\alpha=2$, $w=1$. The displayed map cycles the overgroups, and $N=Z(Q_8)\times C_4$. Every map to $C_4$ factors through $C_2^2\times C_4$, so every surjection has the same mod-two kernel. GAP found four complementary planes but **one** liftable plane, fixed, and no moved classes. The same holds in `SmallGroup(16,10)`. Say “planes”, not “kernel classes”. In fact the liftable complements are either the fixed one alone or all four: the image of reduction $\operatorname{Hom}(P,C_4)\to (P/\Phi)^*$ is invariant and linear; the three moved forms are independent (see below), and any nonempty invariant set of liftable complements contains the fixed form by summing an orbit.

2. **Major — lines 32, 42–43 and 156–158: three images do not give a closed relator set.** Testing `ForAny(vset, r->not R10Sg(r) in vset)` on `vset:=Concatenation(List(rels,R10Orb))` failed closure in **512/600 s10** and **497/600 s11** trials. For s11 tag `[[5,2,17,4],4,2]`, $w=a^2$ and $\sigma^3(u)=ua^2b^2(ab)^{-2}$. Its sixteenth power is not among the three images of $u^{16}$ as reduced free words, and all other relators have zero $u$-exponent sum. This concerns literal lists, not their normal closure. The automorphism checks on $Q,P$ salvage the reported data. Moreover `R10TestP` logs a failed automorphism but does **not** reject it before scoring (`sym_search_k.g` lines 62–81 and the analogous block in `sym_search.g`). The distinction had no effect in these runs.

3. **Major — lines 13, 35, 116–118, 234–235: stability depends on the marking and the chosen automorphism.** The inversion claim needs the K-fixed qualification of lines 113–115. In $C_4^3=\langle a,b,u\rangle$ with $\alpha=1$, both $u\mapsto u$ and $u\mapsto u^{-1}$ give cycling maps moving $D$. Yet cycling the basis pair $au^{-1},b$ by the same rule and fixing $u$ gives another cycling automorphism fixing $M,N,D$ for that very marking (`verify_2_classes.g`). Thus the chosen map's moving $D$ does not show that no stabilizing cycling map exists. The cited arguments do not apply **via this map**; that is all one may infer.

4. **Minor — lines 22, 197–208.** `cand_s11.g` is omitted, and there is no `cand_s6.eval` or `cand_s11.eval` in the supplied directory. The class-two description is correct of the single overall 4/7 leader s10; none of the s11 ties at 2/7 had ambient class two. Give the two rows separately.

5. **Minor — lines 100–102, 191–192 and 221–222.** The supplied Proposition A scripts checked intersections, indices and equality patterns, not the square-character identity itself. The independent screen above tested that identity. The 131 rows meet the stated size filter, not necessarily the open hypotheses: 84 have $N^{ab}=C_2^4\times C_4$, 46 have $C_2^3\times C_8$ and s4 tag `[[11,5,2,21,4],4,6,3]` has $C_2^2\times C_{16}$, already excluded by rank.

6. **Minor — lines 9–12, 122–132 and 218.** The commuting-lifts argument forces “abelian or rank at least four”, not rank at least four for arbitrary commuting lifts. The stronger statement is valid under round 9 §2's nonabelian-$D$ convention. Likewise the order-three part alone does not act “as $A_4$”; it is the group generated **together with conjugation by $P$**, as correctly stated in C(ii).

## Independent proof checks

* **Lemmas 1–2.** Require the specified maps to descend, as checked. Every twist lies in $\Phi$, yielding the asserted intertwining on $P/N$. Since $u\in N$ maps to a generator of $C_4$, the product map onto $C_4\times C_2^2$ is surjective without needing to assume $N=\langle u\rangle\Phi$ first. Rank three and that equality follow.
* **Lemma 3.** On $X$ the operator $s$ sends $\bar a$ to $\bar b$ and $\bar b$ to $-\bar a-\bar b$, so $1+s+s^2=0$. Alternatively, if $\bar a$ has order $2^k$, so does $\bar b$. A nonzero kernel from $(\mathbb Z/2^k)^2$ to $X$ would meet its order-two layer, irreducible under $s$ since $x^2+x+1$ has no binary root. It would therefore kill the whole layer, contradicting the order of $\bar a$.
* **Proposition A(1–4).** $N/\Phi$ is a line outside $K/\Phi$. Thus $D=M\cap\Phi$ with index two in $\Phi$. Halving $\varphi|_\Phi$ into $C_2$ yields the asserted map, unique since squares generate $\Phi$. Conversely $K=\{x:x^2\in D\}$, proving both distinctness and equivariance. The commutator identity at line 89 uses the correct convention.
* **Corollary A′, precise statement.** Maschke applies to the **image** of order three. A complement is a graph over the irreducible plane; its invariant graph map to the trivial line is zero. The three others form one orbit. **Corollary B**, as stated in its body, follows because generators modulo $\Phi$ generate $P$.
* **Lemma C.** The kernel of the action on $P/\Phi$ acts freely on lifts of any fixed ordered basis: fixing a generating tuple fixes the group. The number of lifts is a power of two, so the kernel is a 2-group. This proves (i) independently of the citation. For (ii), round 8 NO Theorem 6 gives the needed faithful action for witnesses. Conjugating that Klein four by the order-three part cycles its three nonidentity elements. Its semidirect product with the order-three group is $A_4$.

## Additional partial disproof: no rank-three K-moved witness at order 4096

Suppose $d(P)=3$ in Case 2, and a cycling automorphism fixes $N$ and moves $K$. On $V=P/\Phi$ it fixes the line $L=N/\Phi$ and induces order three on $V/L$. Its action on $V$ has order three: in a basis starting with $L$ the off-diagonal block of its cube vanishes by $1+A+A^2=0$ on $V/L$. By the argument for C(i) we can take its order-three part $\tau$, still moving $K$.

The three orbit forms $\varepsilon_i$ of $\varepsilon_K$ on $V$ are distinct, each nonzero on $L$, hence independent: no pair sums to zero and the triple sum restricts nontrivially to $L$. They lift to maps to $C_4$ by transporting $\varphi$. Together these maps surject onto $C_4^3$ by surjectivity modulo two. The restriction to $M$ surjects onto the last two factors when the first map is $\varphi$.

In a witness of order 4096, round 9 NO Corollary 5 and Theorem 16 give $d(N)\ge4$ and $|N^{ab}|=64$. Since $M^{ab}\cong N^{ab}$ surjects onto $C_4^2$, its type must be $C_4^2\times C_2^2$ (two invariant factors of order at least four and at least four factors total). Thus $P^{ab}$ has exponent at most four since $P=MN$. It is therefore precisely $C_4^3$ by the preceding surjection and rank three. In particular

$$B=N/N'\cong C_4^2\times C_2^2,\quad R=P'/N'\le B,\quad B/R=N/P'\cong C_4\times C_2^2.$$

The last type follows by taking the inverse image of the line $L$ under reduction modulo two in $C_4^3$. Hence $|R|=4$ and $|R\cap 2B|=|2B|/|2(B/R)|=4/2=2$. The order-three automorphism $\tau$ fixes this subgroup setwise, so acts trivially on $R$: neither the automorphism group of $C_4$ nor the stabilizer of a line in $\mathrm{GL}(2,2)$ contains an element of order three.

Now put $T=(P')^2[P',P]$, with powers denoting the subgroup generated by squares. In $P/T$ the derived subgroup is central elementary abelian, so squares are central. Thus $\Phi/T$ is central and $N/T$ is abelian since $N/\Phi$ is cyclic. Consequently $N'\le T$ and $\tau$ acts trivially on $P'/T$. The alternating commutator pairing

$$V\times V\longrightarrow P'/T$$

is bilinear and $\tau$-invariant. For $\ell\in L$, pairing with $\ell$ gives an invariant linear map on $V/L$, necessarily zero since the plane is irreducible nontrivial and the target trivial. Thus the pairing factors through $V/L$ in both variables. The image of $M$ fills $V/L$ since $MN=P$. Its commutators therefore generate the entire target: $M'T=P'$.

This forces $M'=P'$. Otherwise choose a maximal proper $P$-normal subgroup $J$ of $P'$ containing $M'$. Then $P'/J$ is a minimal nontrivial normal subgroup of the finite 2-group $P/J$, hence central of order two (a nontrivial normal subgroup meets the centre). Thus $T\le J$, contradicting $M'T=P'$. But $|M'|=|N'|=|P'|/4$, impossible. This argument is independent of the random trials and does not use the unsettled exponent-eight step of Proposition 17.

**Further consequence at every order.** If $D$ is abelian in this moved setting, the three $D_i=\tau^iD$ are abelian maximals of $\Phi$ with independent defining characters: any relation among the $\theta_i$ would give the same relation among the $\varepsilon_i$ by evaluating on squares. Choose three elements of $\Phi$ mapping to the standard basis under $(\theta_0,\theta_1,\theta_2)$. Every pair belongs to a common $D_i$, so they commute. Their common kernel commutes with all three and is itself abelian, hence $\Phi$ is abelian. It is maximal in $N$, excluded in a witness by `cosci/c1/test3/report.md` lines 75–77 together with the round 6 bound $|N'|\ge16$.

These obstructions do not settle the K-fixed branch, groups without such cycling symmetry, or the original question.
