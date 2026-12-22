# Review of S1 — `proof_gpt63astra_r1.md` (verifier, round 1)

**Verdict: accept.** The proof establishes exactly S1 as stated in `../plan.md` (sewing with factor $4^{k-8}$ for $k\ge4$ matched identity wires; one-vertex rotation by the literal $T^r$ with phase $(-i)^r$ for a ket and $i^r$ for a bra), with no hidden hypotheses. It is a short formal proof; the proof file cites no scripts. I wrote an independent numerical falsification script, described below.

## Hypotheses used (scope check)

- Sewing uses only: $\psi$ is a unit vector and every four-site marginal is $I/256$. It does **not** use the eigen-equation. Requiring $k\ge4$ is exactly what makes $|B|\le4$, so $\rho_B$ is a partial trace of a flat four-site marginal.
- Rotation uses only $T\psi=-i\psi$ and that $D$ and $P_\pi$ are real. It does **not** use flatness.
- Both hypotheses are C3 hypotheses. AME implies $\operatorname{tr}\rho=1$, so the unit-norm assumption is not extra. Nothing else is assumed: there is no invariance under the two cycles separately, and no fixed-point restriction from the lifted $D_8$.
- **Convention.** Content moves $t\to\pi(t)$, then $D$ acts at destinations $0,1$. This agrees with the archived implementations: `notes/aletheia/84ec098c-…/sector_ops.py::apply_T` ("content at cycle position i moves to i+1; then D at position 0") and `36426e0b-…/review_1_checks.py::twist`, whose `dest` is computed by sending digit $j$ to `PI[j]` with signs read at the destination digits $0,1$. So "literal" means the same operator as in L1–L4 and C1–C2.

## Step-by-step check

**§1 Sewing (proved; checked).**
- $\sum_a\psi_{(a,b)}\overline{\psi_{(a,c)}}=(\rho_B)_{b,c}$ is the definition of the partial trace.
- *Pure-state complement step.* $M M^\dagger=I/256$ for a $256\times256$ matrix $M$ gives $16M$ unitary, hence $M^\dagger M=I/256$. So "35 cuts" covers all 70 four-sets.
- *Factor.* Pick $C\supseteq B$ with $|C|=4$. Then $\operatorname{tr}_{C\setminus B}(I_C/256)=4^{4-|B|}/256\cdot I_B=4^{-|B|}I_B=4^{k-8}I_B$. For $k=8$ this is normalization.
- *Splice composition.* The incoming wire at deleted bra port $s$, with exponent $a_1$, and the outgoing wire at deleted ket port $s$, with exponent $a_2$, are joined by $\delta_{b_s c_s}$. This gives $\sum_b (D^{a_2})_{y,b}(D^{a_1})_{b,x}=(D^{a_1+a_2})_{y,x}$. Paths through several deleted ports compose by matrix multiplication. Closed paths give $\operatorname{tr}I=4$ or $\operatorname{tr}D=0$.
- *Extra wires.* The proof correctly states that the substitution holds pointwise in the unsummed endpoints. So extra wires between the same pair, including twisted and non-matching-label wires, are legitimate. A $D$-labelled wire between ket port $s$ and bra port $s$ is not counted in $A$. It correctly becomes a $D$ loop with value $0$.
- There is exactly one factor $4^{k-8}$ per deleted pair. ✔

**§2 Rotation (proved; checked).**
- $P_\pi Z_S P_\pi^{-1}=Z_{\pi(S)}$ holds in the stated convention, so $T^r=\bigl(\prod_{j<r}Z_{\pi^j(H)}\bigr)P_\pi^r$. This gives the stated $e_r(s)$.
- Each four-cycle meets $H=\{0,1\}$ exactly once, which gives $T^4=D^{\otimes8}$ and $T^8=I$.
- Reducing $r$ mod 8 is consistent: $\pi^{-(r+8)}=\pi^{-r}$ and $e_{r+8}=e_r+2\equiv e_r$.
- Formula (2) is correct: $(P_\pi^r\psi)_x=\psi_z$ with $x_s=z_{\pi^{-r}(s)}$.
- *Ket side.* $\sum_{x_s}(D^a)_{y,x_s}(D^{e})_{x_s,z_{\pi^{-r}(s)}}=(D^{a+e})_{y,z_{\pi^{-r}(s)}}$.
- *Bra side.* $(D^{e})^{\mathsf T}D^{a}=D^{e+a}$ with the correct index order, using realness.
- *Phases.* $T^r\psi=(-i)^r\psi$ and $\overline{T^r\psi}=i^r\bar\psi$, and evaluation is linear in each vertex tensor. The resulting phases $(-i)^r$ (ket) and $i^r=\bar\mu^r$ (bra) match the plan's statement of S1.2.
- The remark that the bra operation is $\langle\psi|(T^r)^\dagger$ is correct. My control shows that the ket phase would be wrong for a bra.
- *Combined rewrite.* $F(R G)=\chi^r F(G)$ and $F(RG)=4^{k-8}F(G')$, so $F(G)=\chi^{-r}4^{k-8}F(G')$. This is correct. It is a corollary, not part of the lemma.

**No errors found.**

Minor presentational points, none affecting correctness:
1. "the two copies of each $s$" means the ket and bra ports labelled $s$.
2. The rewire map is a bijection on the eight ports of the vertex, so "each port used once" is preserved. The proof uses this implicitly.

## Independent check (numerical)

The script is `check_s1_review_gpt63astra_r1.py`, and its saved output is `check_s1_review_gpt63astra_r1_output.txt`. It uses floating point throughout, and its convention is the one from the archived `apply_T`.

- **Operator structure.** $T^4=D^{\otimes8}$, $T^8=I$ and formula (2) hold for $r=0,\dots,7$ on random vectors. $\dim V=4^8/8=8192$, because $\operatorname{tr}T^r=0$ unless $r\equiv0\pmod4$, and $\operatorname{tr}T^4=(\operatorname{tr}D)^8=0$. I also produced $\psi\in V$ by the projector $\tfrac18\sum_r\mu^{-r}T^r$, with $T\psi=-i\psi$ confirmed.
- **Rotation.** I used 12 random closed diagrams with 2 kets and 2 bras, 16 wires and random $I/D$ labels. For all 4 vertices and all $r\in\{0,\dots,7\}$, $F(R^r_vG)/F(G)$ equals $(-i)^r$ (ket) or $i^r$ (bra), with maximum relative error $3.8\times10^{-15}$. As a control, a bra rotated with $r=1$ gives a ratio of $+i$, not $-i$.
- **Sewing.**
  - *Test tensors.* No AME state is available, so I used tensors that are exactly flat on the one relevant split. These are isometries $B\to A$ scaled by $2^{-|B|}$; I checked $\rho_B=4^{-|B|}I$ for each one. This tests only the splice combinatorics, which is the part of the argument that is not a one-line partial trace.
  - *Diagrams.* $k=4,\dots,8$, 30 random diagrams with a second, unrelated ket–bra pair. Extra wires on $B$ were twisted or untwisted, internal or external, with forced internal cycles.
  - *Comparison.* $F(G)$ was compared with $4^{k-8}F(G')$, where $G'$ comes from an independently coded path-following splice that keeps loops.
  - *Result.* Where the spliced value is nonzero, the maximum relative error is $5.1\times10^{-15}$. In the 9 cases with an odd ($D$) loop, the spliced value is exactly 0 and $|F(G)|\le1.2\times10^{-13}$, which is roundoff. In total there were 23 internal loops.

## Conclusion

The proof is a complete and rigorous proof of S1 exactly as stated. As the proof itself says, it does not prove C3: the plan's dimension-free barrier shows that S1 alone cannot close C3.
