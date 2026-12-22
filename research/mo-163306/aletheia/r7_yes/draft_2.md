# MO 163306, round 7, YES track: draft 2

**Status: no witness found. I do not claim the question is solved.** The best evaluator score this round is **77.5**,
for `cand_f1_128_1617_1.g` ($|P|=2048$). That candidate lies outside every excluded region, but $M_1'\not\cong N'$ (§5).

Notation is as in `CONTEXT.md`: Case 2, $D=M\cap N$, $P/D\cong C_4\times C_2^2$, $N/D\cong C_4$, $M/D\cong C_2^2$.
A *cycling automorphism* is $\tau\in\operatorname{Aut}P$ with $\tau(N)=N$ that induces an element of order 3 on
$P/N\cong C_2^2$. For $X\subseteq P$, $c_k(X)=\#\{x\in X:x^{2^k}=1\}$. All paths are relative to
`research\mo-163306\aletheia\r7_yes`.

## STEP 0 (mechanical screen, for the verifier)

| file | command / driver | recorded output |
|---|---|---|
| `cand_f1_128_1617_1.g` (**new**, best) | `evolve\evaluate.ps1 aletheia\r7_yes\cand_f1_128_1617_1.g 540` | `.eval`: **77.5**, `Case2 \|P\|=2048 d=4 MNmatch=0.5 Gmatch=1.` |
| `cand_f1_128_2140_1.g` (new) | same, 540 s | `.eval`: **19**, `Case-2 pair with \|N'\| <= 8` (the evaluator's own choice of pair, not ours; see §5) |
| `cand_m2_64_197_23.g` (draft 1) | same, 580 s | `.eval`: **10**, `d(P)>5 too many N` (evaluator cutoff) |
| `chk_1617.g`, `chk_2140.g` | GAP direct | `chk_1617.out`, `chk_2140.out`: invariants of the designated triple (§5) |
| `moved.g` (F1, $\lvert D\rvert=64$) | `run_moved_{a..e}.g` | `moved_*.out`, 0 `INVMATCH`/`WITNESS` |
| `moved2.g` (F2, $\lvert D\rvert=64$) | `run_m2_{a..d}.g` | `m2_*.out`, 0 `INVMATCH`/`WITNESS`/`BADSIZE`/`NOTCENTRAL` |
| `moved128.g`, `moved128b.g`+`drv128.g` (F1, $\lvert D\rvert=128$, **new**) | `run_128_{a..l}.g` | `f1_128_{a..l}.out`: 48 actions, 0 `INVMATCH`/`WITNESS` |
| `moved2_128.g`, `moved2_128b.g` (F2, $\lvert D\rvert=128$, **new**, partial) | `run_m2_128_{a,b,c}.g` | `m2_128_{a,b,c}.out`: 0 `INVMATCH`/`WITNESS`/`BADSIZE`/`NOTCENTRAL` (§4.2) |

The screen is simple. `Select-String -Path *.out -Pattern '^INVMATCH|^WITNESS'` returns nothing. Every
`SEP` line names the first differing kernel invariant, and the `diff=` field (in the $|D|=128$ F1 logs) lists every
differing invariant. The invariant vector `Inv7` is: 1 $|X'|$, 2 $X^{ab}$, 3 $(X')^{ab}$, 4 $Z(X)^{ab}$,
5 $\exp X$, 6 class, 7 $|\Omega_1(X)|$, 8 $\Phi(X)^{ab}$, 9 the histogram of (order, class size).

## 0. Response to review 1

| issue | action |
|---|---|
| 1 (false "$\lvert N'\rvert\le8$ always" in F1) | **Retracted.** Ids 242 and 245 have $\lvert N'\rvert=16=\lvert P'\rvert$, and 46 of the first 294 actions have $\lvert M_1'\rvert=\lvert N'\rvert$. It is replaced by the reviewer's **proved** bound $\lvert D:N'\rvert\ge8$, which I extend in Proposition 7. |
| 2 (stage-5 row misread) | **Corrected** (§3.2). `M1=4 N=8` at stage 5 is $\exp$. Both derived orders are 4, and three invariants differ. |
| 3 (Lemma 4 last sentence) | **Corrected.** The $k=1$ equality is stated only under the hypothesis $c_1(M_1)=c_1(N)$. |
| 4 (scope of Lemma 3) | **Corrected.** The fixed kernel is excluded only for a minimal witness or for $\lvert P\rvert\le2048$. |
| 5 (stale snapshot) | **Corrected** with recounted totals from the final logs (§3). |
| 6 (attribution) | **Corrected** (§1). |
| 7 ("most bases admit none") | **Retracted.** In F1 at $\lvert D\rvert=64$, 28 of 49 processed bases admit an action. |

## 1. Reductions for a cycling automorphism (mostly not new)

**Attribution.** The four-complement orbit argument (Lemma 2) and the moved-coset count (Lemma 4) are in round 5
YES `draft_2.md`, Proposition 4. The descent used in Lemma 3 is round 6 YES `draft_2.md`, Theorem 8 and Corollary 9.
The exclusion of abelian $D$ for a cycling automorphism stabilising $D$ (moved kernels included) is the *additional
theorem* of round 5 YES `review_2.md`. This round contributes the searches, Lemma 5, Lemma 6 and Proposition 7.

**Lemma 1.** If $\tau$ is cycling, then $G_1\cong G_2\cong G_3$. So $(P,M,N)$ is a witness iff $M\cong N$.
*Proof.* $\tau(N)=N$, so $\tau$ permutes the three maximal subgroups containing $N$ as it permutes the three lines
of $P/N$. An element of order 3 of $GL_2(2)$ permutes the three lines cyclically. $\square$

**Lemma 2.** Let $D\trianglelefteq P$ with $P/D\cong C_4\times C_2^2$ and $N/D=\langle\bar a\rangle\cong C_4$. The
normal $M\ge D$ with $P/M\cong C_4$ and $M\cap N=D$ are exactly the preimages of the four complements of
$\langle\bar a^2\rangle$ in $\Omega_1(P/D)\cong C_2^3$. A cycling $\tau$ with $\tau(D)=D$ fixes exactly one of them,
$M_0$, and permutes the other three cyclically. (The proof in draft 1 is unchanged. The review confirmed it and noted
that $\tau$ need not have order 3.)

**Lemma 3 (corrected scope).** Let $(P,M,N)$ be a witness with a cycling $\tau$ fixing $D$. If $M=M_0$, then
$(N,D,\varphi(D))$ is a witness of order $|P|/4$ (round 6 Theorem 8). Hence $M\ne M_0$ **if $P$ is a minimal
witness, or if $|P|\le2048$** (by the exhaustive census through order 512). For larger non-minimal witnesses Lemma 3
gives only descent. It does not exclude $M=M_0$.

**Lemma 4 (corrected).** With $M_0/D=\langle\bar b,\bar c\rangle$ and $M_1/D=\langle\bar b\bar a^2,\bar c\rangle$,
for every $k$:
$$c_k(M_1)=c_k(N)\iff c_k(Db)+2c_k(Dba^2)=c_k(Da^2)+2c_k(Da).$$
Since $c_1(Da)=0$, **if** $c_1(M_1)=c_1(N)$ (in particular for a witness), then $c_1(Db)+2c_1(Dba^2)=c_1(Da^2)$.
The unconditional form in draft 1 was false. In $P=C_4\times C_2^2$ with $D=1$, the left side is 3 and the right
side is 1. (The proof of the equivalence is unchanged: the cycling symmetry equalises the three unshifted and the three
shifted cosets, and inversion pairs $Da$ with $Da^3$.)

## 2. The families and a new structural proposition

**F1 (split).** $S=D\rtimes_\rho(\langle z\rangle\times A_4)$, $|z|=4$, $V=\langle b,c\rangle\trianglelefteq A_4$,
$P=D\rtimes(\langle z\rangle\times V)$, $N=D\rtimes\langle z\rangle$, $M_0=D\rtimes V$,
$M_1=D\rtimes\langle bz^2,c\rangle$. **F2 (non-split in the $C_4$ direction).** As in draft 1, Lemma 6:
$P=\langle D,\hat z,V\rangle/\langle\hat z^4d^{\mp1}\rangle$ with $\hat z$ acting by $\alpha\in
C_{\operatorname{Aut}D}(\rho(A_4))$, $\alpha^4=\operatorname{inn}(d)$, and $d$ fixed by $\alpha$ and $\rho(A_4)$. In
both families the element $t\in A_4$ of order 3 induces a cycling automorphism fixing $D$ and $N$. So by Lemma 1,
$(P,M_1,N)$ is a witness iff $M_1\cong N$.

**Lemma 5** (draft 1, confirmed by the review). In F1 with $|P|\le2048$ (in general: for a witness not lifted from a
smaller one), a witness needs $|\rho(z)|=4$, $\rho|_{A_4}$ faithful, and $D$ nonabelian.

**Lemma 6** (draft 1, confirmed). The F2 construction is well defined: $|P|=16|D|$, $P/D\cong C_4\times C_2^2$, and
$t$ is cycling. The review notes, correctly, that this does not show that a nontrivial $d$ always gives a genuinely
non-split extension.

### Proposition 7 (necessary structure in F1 and F2)
Let $(P,M_1,N)$ be a witness in F1 or F2. Put $W:=D/N'$. Then:

1. $N'=D'[D,\hat z]$, it is normal in $P$ and $A_4$-invariant, $W$ is abelian, $\hat z$ acts trivially on $W$, and
   **$A_4$ acts faithfully on $W$**. Hence $|W|\ge8$, and $|W|=8$ forces $W\cong C_2^3$.
2. $|D|\ge128$, i.e. $|P|\ge2048$. If $|D|=128$, then $|N'|=16$, $W\cong C_2^3$, $\Phi(D)\le N'$ and $d(D)\ge3$.
3. $P'=M_1'N'$ and $P'/N'=[W,V]$. Hence $|N':J|=|[W,V]|$ with $J=M_1'\cap N'$. If $|D|=128$, then
   $|[W,V]|\in\{2,4\}$, so $|J|\in\{4,8\}$.
4. (F1 only.) $N^{ab}\cong W\times C_4$ and $M_1^{ab}\cong D/M_1'\times C_2^2$. Hence
   $W\times C_4\cong D/M_1'\times C_2^2$, and if $|D|=128$, then $D/M_1'\cong C_4\times C_2$.

*Proof.* (1) $N=D\langle\hat z\rangle$ with $N/D$ cyclic, so $N'\le D$. The subgroup $L:=D'[D,\hat z]$ is normal in
$D$ because it contains $D'$, and $\hat z$-invariant because $[x,\hat z]^{\hat z}=[x^{\hat z},\hat z]$. Since $N/L$
is generated by the abelian $D/L$ and the image of $\hat z$, which centralises $D/L$, $N/L$ is abelian. So $N'=L$,
and $\hat z$ acts trivially on $W=D/N'$. $N'$ is characteristic in $N\trianglelefteq P$, so $N'\trianglelefteq P$.
Also $t$ normalises $N$, so $N'$ is $A_4$-invariant. The following faithfulness argument is the reviewer's
(`review_1.md`, "A replacement"). The kernel of the $A_4$-action on $W$ is normal in $A_4$, so it is $1$, $V$ or
$A_4$. If it contains $V$, then in $P/N'$ the images of $b,c$ centralise $W$ and $\hat z$ (since $\hat z$ commutes
with $A_4$ in $H$), and they commute with each other. Then $P/N'$ is generated by the abelian $N/N'$ and a commuting
abelian group, so $P'\le N'$. This contradicts $|N'|<|P'|$ (round 1 Theorem B). So $A_4$ acts faithfully. Next,
$|\operatorname{Aut}C_2|=1$, $|\operatorname{Aut}C_4|=2$, $|\operatorname{Aut}C_2^2|=6$, $|\operatorname{Aut}C_8|=4$
and $|\operatorname{Aut}(C_4\times C_2)|=8$, so none of these contains $A_4$. Hence $|W|\ge8$ with equality only for
$C_2^3$.

(2) $|N'|\ge16$ (round 6) and $|W|\ge8$ give $|D|\ge128$. If $|D|=128$, both bounds are equalities, so $W\cong C_2^3$.
$W$ is elementary abelian, so $\Phi(D)\le N'$ and $d(D)=\dim D/\Phi(D)\ge3$.

(3) In $P/N'$ the group $W$ is a normal abelian subgroup. The image of $\hat z$ centralises $W$ and $V$, and
$P/N'=W\langle\hat z\rangle V$. So $(P/N')'$ is generated as a normal subgroup by $[W,V]$, which is already an
$A_4$-submodule (since $V\trianglelefteq A_4$) and is centralised by $\hat z$ and $W$. Hence $P'/N'=[W,V]$. For
$M_1=D\langle b\hat z^2,c\rangle$, $M_1'N'/N'\le[W,V]$ for the same reason. It contains $[W,b\hat z^2]=[W,b]$ and
$[W,c]$, and it is invariant under conjugation by $c$. Since $w^{bc}w^{-1}=(w^bw^{-1})^c\,(w^cw^{-1})$ (additively,
$w(bc-1)=w(b-1)c+w(c-1)$), it also contains $[W,bc]$, hence $[W,V]$. So $M_1'N'=P'$, and
$|P'|=|M_1'||N'|/|J|$ with $|M_1'|=|N'|$ gives $|N':J|=|P':N'|=|[W,V]|$. If $W=\mathbb F_2^3$, then $[W,V]\ne0$ by
faithfulness. Also $[W,V]=W\cdot I$, where $I$ is the augmentation ideal of $\mathbb F_2[V]$. $I$ is nilpotent
because $V$ is a 2-group, so $W\cdot I\ne W$ for $W\ne0$ (Nakayama). So $\dim[W,V]\in\{1,2\}$.

(4) In F1, $N=D\rtimes\langle z\rangle$, $\langle z\rangle\cap D=1$ and $z$ acts trivially on $W$. So
$N/N'\cong W\times\langle z\rangle\cong W\times C_4$, because $\langle z\rangle\cap N'\le\langle z\rangle\cap D=1$.
$M_1=D\rtimes\langle bz^2,c\rangle$ with $\langle bz^2,c\rangle\cong C_2^2$, and $M_1'\le D$ (because $M_1/D$ is
abelian). So $M_1/M_1'$ is an abelian group containing $D/M_1'$ with a complement $C_2^2$, i.e.
$M_1^{ab}\cong D/M_1'\times C_2^2$. Isomorphic groups have isomorphic abelianisations. For $W=C_2^3$:
$C_2^3\times C_4\cong X\times C_2^2$ with $|X|=8$ forces $X\cong C_4\times C_2$ (Krull–Schmidt for finite abelian
groups). $\square$

**Corollary 8.** No F1 or F2 witness has $|D|\le64$ (that is, $|P|\le1024$), whatever the enumeration caps. *Proof.*
Proposition 7(2). $\square$
So the $|D|=64$ computations of §3 are consistency checks only. They are not needed for exclusion.

## 3. Corrected $|D|=64$ data (final logs, recounted)

### 3.1 F1 (`moved_*.out`)
All bases 1–266 were processed (`DONE` for 263–266 in `moved_e.out`; 262 appears twice, counted once). Of the 49
processed bases (nonabelian, $3\mid|\operatorname{Aut}D|\le10^7$), **28 admit at least one action**. Total **349
actions**. First mismatch: $|X'|$ in 297, $X^{ab}$ in 44, $(X')^{ab}$ in 4, $Z$ in 4. Best agreement is 4/9. No
invariant match. **The draft-1 claim "always $|N'|\le8$" was false.** Ids 242 and 245 (three actions each) have
$|N'|=16=|P'|$ and $|M_1'|=4$. They fail both $|M_1'|=|N'|$ and Theorem B.

### 3.2 F2 (`m2_*.out`)
The saved logs have `DONE` for every base through 261 (261 with 464 actions). This gives **8,356 builds**, with first
mismatch $|X'|$ in 3,845, $X^{ab}$ in 4,467, $(X')^{ab}$ in 24, $Z$ in 8 and $\exp$ in 12. The reviewer's replay
finished 262–266 as well: 9,783 builds, stage counts 4,769/4,958/28/12/16, no match (`review_1.md`). The enumeration
restricts $|\alpha|\mid8$. These are parameter counts, not counts of distinct groups. Of the 40 rows with
$|N'|\ge16$, every one fails $|N'|<|P'|$ (as Proposition 7 predicts).

**Corrected near-miss description.** The best rows ($D=\mathrm{SG}(64,197)$, actions 23, 24, 30, 31, $|\alpha|=2$,
$|d|=2$) agree on 6 of 9 invariants. Their *first* difference is the exponent ($\exp M_1=4$, $\exp N=8$; the printed
`M1=4 N=8` is the exponent, not the derived order). The reviewer rebuilt them: both derived subgroups have order 4
($\cong C_2^2$ for action 23), $|P'|=8$, and three invariants differ: $\exp$, $\Phi(X)^{ab}$ ($C_2^3$ against
$C_2\times C_4$) and the class histogram. Action 23 also violates $C_P(M_1)=Z(M_1)$. All of these lie in the excluded
region $|N'|<16$.

## 4. New: the moved families at $|D|=128$ ($|P|=2048$)

Proposition 7(2) gives exact necessary prefilters: $D$ nonabelian, $d(D)\ge3$, $3\mid|\operatorname{Aut}D|$, $\rho$
injective with $V$ nontrivial on $D/\Phi(D)$, and $N'=D'[D,\alpha]$ of order exactly 16 containing $\Phi(D)$. F1 also
needs $|\rho(z)|=4$ (Lemma 5; $|P|=2048$, so Lemma 3 applies unconditionally). The F2 script additionally imposes
$V$ nontrivial on $W=D/N'$ (Proposition 7(1)). The F1 script does not, so it also prints a few rows with $N'=P'$.

### 4.1 F1 (`moved128.g`; per-base 40 s guard via `IO_CallWithTimeout` in `drv128.g` for the last three ranges)
Coverage of SmallGroup(128, 1..2328). Every id is processed **except**:
* 33 bases that hit the per-base time limit: 1016, 1031, 1036, 1038, 1073, 1082, 1083, 1107, 1112, 1115, 1116,
  1120, 1543, 1550, 1557, 1572, 1578, 1579, 1580, 1584, 1588, 1592, 1595, 2170, 2188, 2190, 2198, 2199, 2208, 2209,
  2210, 2215, 2220 (`TIMEOUT` lines; 1016 from a test run with the same driver), and
* 8 bases with $|\operatorname{Aut}D|>2\cdot10^6$: 998, 1599, 2151, 2152, 2155, 2163, 2172, 2173 (`CAPPED`).

(The runs `a`–`d` and `e`–`i` overlap. Duplicate `SEP` lines are counted once.)

**Results.** There are 48 admissible actions on 14 bases: 1389, 1390, 1602, 1617, 1618, 1639, 1640, 1755, 1756,
1759, 1760, 2140, 2142, 2169. **No invariant match.** First mismatch: $|X'|$ in 8, $X^{ab}$ in 20 and $(X')^{ab}$ in
20. So 40 of the 48 actions have $|M_1'|=|N'|=16$. In 28 of them all five checked necessary conditions hold
($|N'|\ge16$, $|N'|<|P'|$, $C_P(N)=Z(N)$, $\Omega_1Z(P)\le D$, $J\ne1$). These are the first constructions in this
project with $|M'|=|N'|\ge16$ that pass every one of those checks. The bases 1389 and 1390 have $N'=P'$, so $V$ acts
trivially on $W$ there. Proposition 7(1) excludes them.

### 4.2 F2 (`moved2_128.g`; partial)
Bases processed to `DONE`: 164, 178, 463, 511, 512, 571, 574, 575, 999, 1388 (`m2_128_a.out`, `m2_128_b.out`).
`TIMEOUT` (60 s): 1005, 1009, 1014, 1346, 1389. In these 96 builds the first mismatch is $|X'|$ in 88 (for example
$|M_1'|\in\{8,32\}$ against $|N'|=16$) and $X^{ab}$ in 8. The best agreement is 4/9. There is no invariant match, and
no `BADSIZE` or `NOTCENTRAL`. A further run over the remaining A4-admitting bases (1390 onwards, starting with 1617)
is `m2_128_c.out`. Its result is recorded in the addendum at the end **only if it finished before this draft was
closed**. Otherwise **F2 at $|D|=128$ is incomplete**.

## 5. Best near-miss: $D=\mathrm{SG}(128,1617)$, F1 action 1 (`cand_f1_128_1617_1.g`)

`chk_1617.out` (direct GAP on the designated triple):

| invariant | $M_1$ | $N$ |
|---|---|---|
| $M,N\trianglelefteq P$, $P/M$, $P/N$, $M\cap N=D$ | ✓, $C_4$ | ✓, $C_2^2$ |
| order, $d(P)$ | 512, $d(P)=4$ | 512 |
| $\lvert X'\rvert$ ($\lvert P'\rvert=64$, $\lvert J\rvert=4$, $P'=M_1'N'$) | 16 | 16 |
| $X^{ab}$ | $C_2^3\times C_4$ | $C_2^3\times C_4$ |
| $X'$ | **$C_4\times C_2^2$ (abelian)** | **nonabelian, $(N')^{ab}=C_2^3$** |
| $Z(X)$ | $C_2^3$ | $C_2^3$ |
| $\exp$, $\lvert\Omega_1\rvert$ | 8, 256 | 8, 256 |
| class | **3** | **5** |
| $\Phi(X)^{ab}$ | **$C_2^3\times C_4$** | **$C_2^3$** |
| $C_P(X)=Z(X)$ | ✓ | ✓ |

It agrees with Proposition 7: $W=C_2^3$, $D/M_1'=C_2\times C_4$, $|N':J|=4=|[W,V]|$. The evaluator scores 77.5:
the $G_i$ match fully (as Lemma 1 forces) and the kernels match on half of its invariants. Because $M_1'\not\cong N'$,
it is not a witness. Here $d(M')=3$ and $|M'|=16$, so it is outside every excluded region in `CONTEXT.md`, except that
the kernels themselves differ. The other base actions that pass all five checks (1602, 1618, 1639, 1640, 2169) also
separate at $(X')^{ab}$ or $X^{ab}$, with the class always differing as well (`diff=` field).

`cand_f1_128_2140_1.g` has $|M_1'|=32\ne|N'|=16$ (`chk_2140.out`). The evaluator scores it 19 because it ranks its
own choice of pair in $P$, which has $|N'|\le8$.

## 6. Obstructions per family

| family | status | obstruction |
|---|---|---|
| F1, F2 with $\lvert D\rvert\le64$ | **proved impossible** (Corollary 8) | $A_4$ faithful on $D/N'$ forces $\lvert D\rvert\ge8\lvert N'\rvert\ge128$ |
| F1 with $\rho(z)^2=1$ or $V\le\ker\rho$ | proved impossible at $\lvert P\rvert\le2048$ (Lemma 5) | $M_1\cong M_0$, or Theorem B |
| F1, $\lvert D\rvert=128$ | computed, except 33 timed-out and 8 capped bases | $(M_1')^{ab}\ne(N')^{ab}$ or $M_1^{ab}\ne N^{ab}$ or $\lvert M_1'\rvert\ne\lvert N'\rvert$; best 5/9 |
| F2, $\lvert D\rvert=128$ | partial (10 bases) | $\lvert M_1'\rvert\ne\lvert N'\rvert$ or $X^{ab}$; best 4/9 |

## 7. What is proved, what is missing

**Proved (new this round):** Proposition 7 and Corollary 8, with part (1) due to the reviewer. Lemma 5 and Lemma 6.
The corrected Lemma 3 and Lemma 4, whose content is from rounds 5 and 6.

**Computational, finite:** no witness in F1 at $|D|=128$ outside the 41 listed bases, and none in F2 at $|D|=128$ on
the 10 processed bases.

**Missing.** (a) The 41 skipped F1 bases and most of F2 at $|D|=128$. (b) $|D|\ge256$, where $|W|=16$ allows
$W\in\{C_2^4,C_4^2,\dots\}$ and $|N'|=16$ with $|W|\ge16$, or $|N'|=32$. (c) A conceptual reason why
$(M_1')^{ab}\ne(N')^{ab}$ in the near-misses. In 1617, $N'=D'[D,z]$ is nonabelian of class 2 while
$M_1'=D'[D,bz^2][D,c]$ is abelian. (d) Witnesses with no cycling symmetry at all. **The question remains open.**

## Addendum: `m2_128_c.out` (F2 at $|D|=128$, third run; snapshot at 04:28:56)

The run hit its 570 s wall-clock limit **before** reaching `ALLDONE`. The data below is partial.
- `DONE`: 1602, 1608, 1613, 1616, 1617, 1618, 1620, 1621, 1631, 1633, 1634, 1639, 1640, 1646, 1648, 1690, 1714, 1755,
  1756, 1757, 1758, 1759, 1760, 2137, 2138, 2139, 2140, 2141, 2142 (29 bases).
- `TIMEOUT` (per-base limit): 1390, 1622, 1623, 2153, 2154, 2169.
- Builds: 132. First mismatch (`Inv7` index): $|X'|$ (index 1) in 44, $(X')^{ab}$ (index 3) in 80, and nilpotency
  class (index 6) in 8. The best agreement is **6/9**. All 8 of the index-6 rows are on base 1621, and they have
  region vector all `true`, with class $(M_1,N)=(4,5)$.
- There is no `INVMATCH` and no `WITNESS`.

The run did not reach any base after 2169 in its list. With the timeouts in runs a/b, this means F2 at $|D|=128$
**remains incomplete**. No F2 action at $|D|=128$ found so far gives $M_1\cong N$.
