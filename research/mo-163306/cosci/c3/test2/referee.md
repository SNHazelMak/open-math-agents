# H6 referee report — accept L2–L3 and L9, not a disproof

The fixed-point descent through a maximal subgroup of $M$ cannot fire. The intrinsic hyperplanes are nevertheless useful: **their abelianizations separate all three G-matched examples**. This contradicts the last inference in §3. Also, the assertion about $t^4\in U(M)$ needs its dimension guard. The best new nontrivial claim is accepted; neither the existence problem nor case B is settled.

## Mechanical screen

I replayed `run32.g`, `run64.g`, `run128.g`, `nm1.g`–`nm4.g`, `q1.g` with their libraries, using the bundled GAP under `timeout 570`. See the corresponding logs in `referee/`. No failed check or time cap occurred in the author's runs. The forward-reference warning for `Candidate` when loading `evaluate.g` is harmless. I ran unchanged copies of `evolve/evaluate.ps1` and `evaluate.g` in the referee directory to keep evaluator scratch writes local. The evaluator was updated during review, so I repeated all four scores; they did not change. There is no new `Candidate()` in the submission.

| Input | Order | Score | $a(N),a(M);a(G_i)$ | Exterior counts | $i(t^2D)$ vs $i(m_iD)$ |
|---|---:|---:|---|---|---|
| `cand_Q256.g` | 4096 | 87.14 | 1,1; 1,1,1 | 64,64,64 | 96 vs 32,32,32 |
| `cand_256_53064.g` | 4096 | 87.14 | 1,1; 1,1,1 | 64,64,64 | 96 vs 32,32,32 |
| `cand_128_1621.g` | 2048 | 20 | 1,1; 1,1,1 | 32,32,32 | 56 vs 8,8,24 |
| `cand_stem.g` | 4096 | 85 | 1,1; 2,1,2 | 0,128,0 | 64 vs 0,64,0 |

These are the explicit `Marking9`, `Marking8` and `stemcheck.g` markings, up to permutation of the lines. `referee/marked.g` verifies the stem isomorphism by generators. `q1.g` tests that there are no cyclic order-four quotients rather than printing the abelianization; I separately computed $K^{ab}=C_2^6$ for Q256 and 53064. A separate B control $(C_8\circ Q_8)\times C_4$ with unequal kernels exercises all eight cyclic kernels of its $K$ and verifies $J^+D=K$. It is not a witness.

`referee/independent.g` uses chains of maximal subgroups, direct element counts and maximal subgroups containing the involutions, rather than the author's abelian quotient enumeration and conjugacy-class normal closures. It tests restriction on the set of character kernels, the three even overgroups, all $K$-normal maximals of $M$, parity, the balanced-count implications and both spanning cases. No small-marking test can establish a statement conditional on the existence of a minimum witness.

Run `RefScan(n);` after loading `independent.g`, once per order. All independent checks completed: `ind32.out` covers 400 markings, `ind64.out` 7,232 (including unequal kernels at both orders), and `ind128.out` 5,996 isomorphic-kernel markings. The independent isomorphic-kernel counts and dimension split agree exactly with the replay. Among the broader controls there were 32 common-involution descents to test, 56 nonempty families $S$, and 60 A and 16 B patterns with balance and three positive pieces. These controls do not have all the witness hypotheses.

## Proof and claim audit

* **L0 — trivial_or_known** (lines 12–19). Correct: subtract $c(N)$, and if the exterior counts vanish use $c(M)=c(N)=c(P)$ and descent by the common nontrivial $T$. Already Round 9 NO `draft_2.md`, Lemma 1, also c2/test2 H2.5. L1 follows from Lemma A and $N\not\le K$.
* **L2–L3 — accept** (24–33). Restriction is well-defined since $T(N)\le T(G_v)$. Only the character with kernel $N$ could be nonzero in the restriction kernel, and an exterior involution excludes it. The quotient by $T(X)\Phi(X)$ is elementary abelian; characters separate its points. Dimension one and nonzero parity therefore identify $L$ and each $E_v$. Characteristicity gives normality and transfers the indicated isomorphisms. L4 is exact from $K/D$.
* **T1–T2 — accept** (38–52), valid but redundant for exclusion. L5 says $H\triangleleft P$ unnecessarily: only $H\triangleleft K$ is used or needed, including for a fixed $J$ in T2. The square of every element in the outer coset of $K/J$ is $t^4J$. A cyclic quotient produces exactly the smaller witness stated. Conjugation by $t^2$ is an involution on the family since its square is inner in $M$. In fact under the guard **the family is empty**: $c(J)=c(L)=c(N)=c(M)$ forces $T(M)\le J$, so $J=U(M)$ and T1 applies.
* **L6 — trivial_or_known** (60–62). Subtract $c(D)$ from the two counts and use Lemma A. L7 follows by considering whether the given involution is in $M$.
* **C8 — wrong as unguarded in the self-report; the guarded dead-end conclusion is correct** (68–73, 118–124). An exterior involution of $K\setminus M$ rules out a cyclic order-four $K/J$ because its image has order two outside $M/J$, impossible in $C_4$. This excludes all fixed members of $S$. To substitute $J=U(M)$ one must know $a(M)=1$; otherwise $U(M)$ need not be maximal. Read “$K/J$ cyclic” on line 73 as “$K/J$ cyclic of order four” (already $J=M$ gives $C_2$). The elementary/elementary analogue is consistent but this does not rule out all possible further arguments by iteration. See countercontrol below.
* **L9 — accept** (75–82). Write $a=t^2D$. In A there is an involution above $a$ and one above $v$ or $a+v$ for each nonzero $v$; this spans each $E_v/D$ and collectively $K/D$. In B, balance removes the pure $v$ cosets and the sum of the three $a+v$ is $a$. The statements about $T(M),T(N)$ then follow directly.
* **T2prime — accept** (84–89). Minimality excludes a cyclic kernel isomorphic to $L$ if all $E_v$ are isomorphic. The supplementary assertions refer to any cyclic order-four kernel, not a hypothetical existing isomorphic one. Its parity kernel contains $T(K)=T(P)$ by Lemma A, so L9 gives $J^+D=K$; L7 excludes $J\le M$.
* **COMP-small — accept** (93–107). Replay gives 80, 568, 5,996 isomorphic-kernel markings, 4,256 with $a(N)=1$, no local failures. At 128 the split is 3,608/2,388. Exactly 16 have two positive pieces, none three. Do not confuse `stats.guard` (dimension only) and `r.guard` (also three positive pieces). The empty-family result in dimension one follows theoretically as above.
* **COMP-nearmiss — wrong in its separation conclusion** (108–115). `nm.g` limits itself to six rows and checks only abelianizations and centre sizes for the kernels and abelianizations for the overgroups. It does not check $H\simeq L$. `H6Inv` counts involution **classes**, not involutions. The numerical entries in the table above reproduce, but the 2048 marking fails L6 and the stem actually has $M\simeq N$. See the separate hyperplane test below.
* **CaseB — no_proof**, accurately labelled conjectural. B implies $T(M)\le D$ and $\Phi(M)\le D$, hence $U(M)\le D$ and $a(N)=a(M)\ge2$. So the guard itself forces A for a witness, but no argument excludes B in larger dimension.

One extension of the empty-family observation: if $a(M)\le2$ then conjugation by $t$ on $M/U(M)$ has order at most two (a 2-element of $\mathrm{GL}_2(2)$ has order at most two). Any $J\simeq L$ maximal in $M$ contains $U(M)$ by the count argument, so $t^2$ fixes it. Thus L7 excludes **every** member of $S$ in these dimensions, even without equal even overgroups.

## Two independently checked corrections

**The near-misses fail L3.** `referee/hyperplanes.g` computes the unique involution-containing maximals of the explicit kernels. For both 4096 leaders $H^{ab}=C_2^7$ whereas $L^{ab}=C_2^6$; for 1621 it is $C_2^6$ versus $C_2^5$. `referee/matched.g` checks every Case-2 marking satisfying the author's kernel filters and equality of **all** evaluator overgroup invariants. Each input has four such markings, all with MN match $5/7$ and the same respective discrepancies. The bit construction is vacuous, but the characteristic-subgroup invariant is not.

**Why $t^4\in U(M)$ needs qualification.** In `referee/guard_control.g` take $A=C_4^4$ and let $s$ of order four cyclically permute its factors. Put

$$
P=(A\rtimes\langle s\rangle)\times C_4\times C_2,\quad
M=A\times C_4\times C_2,\quad
N=(A\rtimes\langle s\rangle)\times 2C_4\times1.
$$

Both involution counts are 63: including identity $M$ has $16\cdot2\cdot2$ solutions and $N$ has $(16+16)\cdot2$, since $s^2$ swaps two pairs. There are 64 involutions in $K\setminus M$. For a generator $a_1$ of the first factor, $t=sa_1$ belongs to $N\setminus K$ and $t^4$ is the product of all four coordinate generators, not in $U(M)=M[2]$. Here $a(M)=5$. `guard_test.g` verifies this and membership of $t^4$ in every $K$-normal maximal of $M$. Evaluator score 19; the example refutes only the broadened implication, not the guarded theorem or the original problem.

Even adding **isomorphic kernels** does not repair the unguarded implication. Set $X=A\rtimes\langle s\rangle$, $Y=A\rtimes\langle s^2\rangle$ and take

$$
P=X\times X\times Y,\quad M=A\times X\times Y,\quad N=X\times Y\times A.
$$

The kernels are isomorphic by reordering factors, with quotients $C_4$ and $C_2^2$. The first-coordinate $s^2$ is an involution in $K\setminus M$, yet taking $t=sa_1$ in that coordinate gives a fourth power projecting to order four in $A$, while $U(M)$ projects into $A[2]$. This is not a witness: exterior directions with odd second-coordinate parity contain no involution, whereas the third-factor direction contains one. `iso_control.g` and `iso_test.g` verify the setup, order $2^{29}$ and projection; evaluator score 10 ($d(P)=7$).
