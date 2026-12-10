# AME(8,4): audit and proof of the r5s2 no-go for (a) the CWS ((7,4,4))$_4$ route, (b) index-1/index-2 group-code supports, (c) mixed $\mathbb Z_4/\mathbb Z_2^2$ stabilizer states

*Aletheia loop, generator draft 1 (nogo-index12), 2026-12-10. Audits `notes/findings.md` [r4s1], [r5s2], `notes/dead_ends.md` [r4s1], [r5s2], `analysis/r5s2_nogo_abc.py`, `strategies/r5s2.py`.*

## 0. What is claimed, and on what it rests

Throughout, an AME(8,4) state is a unit vector $\psi\in(\mathbb C^4)^{\otimes 8}$ all of whose 4-party marginals equal $I/256$. Every statement below is invariant under local unitaries, so "in some local product basis" may be added everywhere.

| # | Statement | Status | Trust base |
|---|---|---|---|
| B1 | No AME(8,4) state has $\le 256$ nonzero coefficients in a product basis (any support, no group structure). | **proved** | elementary (Lemma M: at most 3 MOLS of order 4) |
| B2 | No AME(8,4) state is supported in a coset of a subgroup of order $512$ of $G=\prod_{i=1}^8 G_i$, $G_i\in\{\mathbb Z_4,\mathbb Z_2^2\}$ (any mix, any identification of basis labels). | **proved, computer- or literature-assisted at one step** | elementary reduction to "no additive $(8,2^7,5)_4$ code"; that fact is (i) Blokhuis–Brouwer 2004 as restated in Kurz 2026 Thm 4.1 ($n_{3.5}(3)=7$), (ii) two independent exhaustive enumerations, (iii) Lemma C (computer) |
| B3 | No AME(8,4) state is supported in a union of two cosets of a subgroup of order $256$ of such a $G$. | **proved, computer-assisted at one step** | elementary reduction to $z\in\{1,2\}$; $z=2$ elementary (partial spreads); $z=1$ splits into an elementary case and one case ("$L_1$ a point") settled only by exhaustive computation (two independent implementations, two mathematical routes); no literature cross-check found |
| C | No stabilizer AME(8,4) state with $z$ sites of type $\mathbb Z_4$ (Weyl) and $8-z$ sites of type $\mathbb Z_2^2$ (qubit pairs, equivalently $\mathbb F_4$) exists, for every $0\le z\le 8$. | **proved** for $1\le z\le 8$ elementary; $z=0$ is Ball–Moreno–Simoens (computer-assisted, cited, not re-verified) | |
| A | No $((7,4,4))_4$ code is a CWS code (i) over a $\mathbb F_4$/$\mathbb Z_2^2$ (qubit-pair) stabilizer state with Pauli word operators, or (ii) over a $\mathbb Z_4$ stabilizer state (any word operators). Hence the CWS route cannot produce AME(8,4). | **proved** modulo cited theorems | (i) Rains/Huber–Grassl (QMDS $\Rightarrow$ pure) + Ball–Moreno–Simoens (no $[[7,1,4]]_4$; computer-assisted, cited); (ii) Rains/Huber–Grassl + no 3-uniform 7-qubit stabilizer state (Huber–Gühne–Siewert 2017; independently re-checked here by exhaustive computation over 7-vertex graphs + Van den Nest–Dehaene–De Moor) |

Not covered (§7): CWS codes over *mixed* $\mathbb Z_4/\mathbb Z_2^2$ bases with $z\in\{1,6\}$ $\mathbb Z_4$-sites; supports that are unions of $\ge 3$ cosets, non-group index-2 OAs, index $\ge4$ supports; group structures on the label set that are not products of per-site groups.

**Scripts** (all outputs saved next to them):
`analysis/aletheia_nogo-index12_rerun_r5s2.py` (+ `.out`, `.log`): re-runs `analysis/r5s2_nogo_abc.py` unchanged; output identical to the archived `.out` (38/38 lines, timings ignored), `ALL CHECKS PASSED`.
`analysis/aletheia_nogo-index12_enum.py` (+ `.out`): independent re-implementation (no shared code) of every exhaustive enumeration, plus an exact brute-force validation of the enumerator.
`analysis/aletheia_nogo-index12_checks.py` (+ `.out`): small exact checks (binary codes, group tables, MOLS(4), partial spreads, all $2^{21}$ 7-vertex graph states, LP cross-checks).

---

## 1. Setting and two basic lemmas

**Sites and labels.** Site $i\in[8]$ carries an abelian group $G_i$ of order 4, $G_i\cong\mathbb Z_4$ ("$\mathbb Z_4$-site") or $\mathbb Z_2^2$; $z:=\#\{i:G_i\cong\mathbb Z_4\}$. A bijection between the computational basis of the $i$-th $\mathbb C^4$ and $G_i$ is fixed (any bijection; changing it is a local permutation unitary). $G:=\prod_i G_i$, $G_T:=\prod_{i\in T}G_i$, $\pi_T:G\to G_T$ the projection. For $x$ in a product of groups, $\mathrm{supp}(x)=\{i:x_i\neq0\}$, $\mathrm{wt}(x)=|\mathrm{supp}(x)|$; for a subgroup $X$, $d(X)=\min\{\mathrm{wt}(x):0\ne x\in X\}$.

**Lemma 1.1 (supports of AME states project onto every 4-set).** If $\psi$ is AME(8,4), then $\pi_T(\mathrm{supp}\,\psi)=G_T$ for every $T\subseteq[8]$, $|T|=4$.

*Proof.* Let $\Psi_T$ be the $256\times256$ matrix $(\Psi_T)_{y,y'}=\psi(y,y')$, $y\in G_T$, $y'\in G_{T^c}$. Then $\rho_T=\Psi_T\Psi_T^\dagger=I/256$, so no row of $\Psi_T$ vanishes: every $y\in G_T$ has some $y'$ with $(y,y')\in\mathrm{supp}\,\psi$. $\square$

**Pauli/Weyl groups and stabilizer states.** On a $\mathbb Z_4$-site the Weyl operators are $X^aZ^b$ ($a,b\in\mathbb Z_4$, $X|x\rangle=|x+1\rangle$, $Z|x\rangle=i^x|x\rangle$, so $ZX=iXZ$), labels $P_i=\mathbb Z_4^2$. On a $\mathbb Z_2^2$-site the operators are two-qubit Paulis, labels $P_i=\mathbb F_2^4$; by Ball–Moreno–Simoens [BMS, Def. 1, Def. 18, Cor. 23] the $\mathbb F_4$-qudit Pauli group $\{X(a)Z(b)\}$ is carried to the two-qubit Pauli group by a fixed single-site unitary $\Psi_{1,2}$ preserving supports, so "$\mathbb F_4$ labels" and "$\mathbb Z_2^2$ labels" are the same up to LU. $\mathcal P$ denotes the group generated by tensor products of these; $\mathcal P$ modulo scalars is $\prod_iP_i$ (labels). The weight of an operator is the number of sites where its factor is not scalar, i.e. the weight of its label. A *stabilizer state* is a vector $|S\rangle$ that is the unique (up to scalar) common $+1$ eigenvector of a subgroup $\mathcal S\le\mathcal P$; $S\le\prod_iP_i$ denotes its label group.

**Lemma 1.2.** Let $|S\rangle$ be a stabilizer state on $n$ sites of dimension 4 with group $\mathcal S$. Then (i) $\mathcal S$ contains no scalar other than $1$, $\mathcal S\to S$ is injective and $|S|=4^n$; (ii) for $T\subseteq[n]$, $\rho_T=4^{-|T|}\sum_{g\in\mathcal S,\ \mathrm{supp}(g)\subseteq T}g|_T$, so $\rho_T=I/4^{|T|}$ iff no $0\ne s\in S$ has $\mathrm{supp}(s)\subseteq T$. In particular $|S\rangle$ is $k$-uniform iff $d(S)\ge k+1$.

*Proof.* A scalar $c\neq1$ fixes no nonzero vector, so (i) first part; then labels determine elements. $P:=|\mathcal S|^{-1}\sum_{g\in\mathcal S}g$ is the orthogonal projector onto the common $+1$ eigenspace ($P^2=P=P^\dagger$, $gP=P$). Every non-scalar tensor-product Weyl/Pauli operator has trace $0$ (a non-identity factor $X^aZ^b$ has zero trace), so $1=\mathrm{tr}P=4^n/|\mathcal S|$. Partial trace over $T^c$ kills every $g$ with a non-scalar factor outside $T$, giving (ii) since $P=|S\rangle\langle S|$; distinct labels give Hilbert–Schmidt-orthogonal operators, so $\rho_T\propto I$ iff the sum has only the identity term. $\square$

## 2. Combinatorial lemmas

**Lemma M (index-1 orthogonal arrays with 4 levels).** For $t\ge2$ there is no orthogonal array $\mathrm{OA}(4^t,t+4,4,t)$ of index 1; equivalently there is no code of length $t+4$ over a 4-letter alphabet with $4^t$ words and minimum distance $\ge5$.

*Proof.* (Equivalence: distance $\ge5=(t+4)-t+1$ means two words agree in $\le t-1$ places, i.e. the projection to any $t$ coordinates is injective, hence bijective.) For $t\ge3$, keep the rows whose first entry is a fixed symbol and delete that column: an $\mathrm{OA}(4^{t-1},t+3,4,t-1)$ of index 1. Iterating, we reach $\mathrm{OA}(16,6,4,2)$ of index 1. Use columns 1, 2 as row/column index of a $4\times4$ grid (bijective by strength 2); each of columns $3,\dots,6$ is then a Latin square (strength 2 with column 1, resp. 2), and two of them are orthogonal (strength 2). So there would be 4 MOLS of order 4. But at most $q-1=3$ MOLS of order $q=4$ exist [Bose 1938]: relabel symbols so every square has first row $(0,1,2,3)$ (this preserves Latin-ness and orthogonality); the entry in cell $(2,1)$ of each square is $\ne0$ (column 1 already has 0), and two squares cannot share it: if both had $s$ there, the pair $(s,s)$ would occur at $(2,1)$ and at $(1,s+1)$. Four distinct values in $\{1,2,3\}$ is impossible. $\square$
*Check:* `checks.out [C]`: 576 Latin squares of order 4, maximum MOLS family size 3.

**Lemma P (binary codes of distance 5).** A binary linear $[z,a]$ code with all nonzero weights $\ge5$ has $a\le g(z)$, where $g(z)=0$ for $z\le4$, $1$ for $5\le z\le7$, $2$ for $z=8$.

*Proof.* Each coordinate that is not identically zero is nonzero on exactly half of the $2^a$ words, so $\sum_{c}\mathrm{wt}(c)\le2^{a-1}z$; hence $5(2^a-1)\le 2^{a-1}z$. For $a=1$: $z\ge5$; $a=2$: $z\ge 7.5$; $a=3$: $z\ge8.75$. $\square$ (Plotkin-type averaging; `checks.out [A]` confirms the table by brute force, as does `r5s2_nogo_abc.out [lemma1]`.)

**Lemma D (duality for group supports; the group case of Delsarte's theorem).** Let $C\le G$ and $C^\perp=\{\chi\in\widehat G:\chi|_C=1\}$, where $\widehat G=\prod_i\widehat{G_i}$ and $\widehat{G_i}\cong G_i$ (so $C^\perp$ lives in a product of groups of the same per-site types; $\mathrm{supp}\,\chi=\{i:\chi_i\neq1\}$). Then $|C^\perp|=|G|/|C|$, and for $T\subseteq[8]$: $\pi_T(C)=G_T$ iff no $1\ne\chi\in C^\perp$ has $\mathrm{supp}\,\chi\subseteq T$. Consequently, $\pi_T(C)=G_T$ for all 4-sets $T$ iff $d(C^\perp)\ge5$.

*Proof.* Characters supported in $T$ are exactly $\chi_T\circ\pi_T$, $\chi_T\in\widehat{G_T}$, and $\chi_T\circ\pi_T\in C^\perp$ iff $\chi_T$ is trivial on $\pi_T(C)$. A subgroup of a finite abelian group is proper iff some nontrivial character annihilates it. $|C^\perp|=|\widehat{G/C}|=|G|/|C|$. $\square$ (The general statement "an OA has strength $t$ iff its dual distance is $\ge t+1$" is Delsarte [Del73]; only this elementary group case is used.)

**Lemma S (structure of groups with distance 5).** Let $H=\prod_{i=1}^8H_i$, $H_i\in\{\mathbb Z_4,\mathbb Z_2^2\}$, $z$ the number of $\mathbb Z_4$ factors, and $X\le H$ with $d(X)\ge5$, $X\cong\mathbb Z_4^a\times\mathbb Z_2^c$. Then
1. for every 4-set $T$ the restriction $\rho_T:X\to H_T$ is injective;
2. $a+c\le 8-\min(z,4)$;
3. $2X$ is (isomorphic to) a binary linear $[z,a]$ code with nonzero weights $\ge5$; hence $a\le g(z)$, and $a=0$ if $z=0$;
4. if $z=8$, then $X[2]$ is a binary $[8,a+c]$ code with nonzero weights $\ge5$, so $a+c\le2$.

*Proof.* (1) $\ker\rho_T$ consists of elements supported in $T^c$, of weight $\le4$. (2) $\rho_T$ maps $X[2]$ (order $2^{a+c}$) injectively into $H_T[2]$, of order $2^{z_T}4^{4-z_T}=2^{8-z_T}$; take $T$ with $z_T=\min(z,4)$. (3) $2\mathbb Z_4=\{0,2\}$, $2\mathbb Z_2^2=0$, so $2X\subseteq\prod_{\mathbb Z_4\text{-sites}}\{0,2\}\cong\mathbb F_2^z$, with $|2X|=|X/X[2]|=2^a$; a nonzero $2x$ lies in $X$, so has weight $\ge5$, and its weight is the Hamming weight in $\mathbb F_2^z$. Apply Lemma P. (4) $H[2]=\{0,2\}^8\cong\mathbb F_2^8$ and $|X[2]|=2^{a+c}$; Lemma P. $\square$

**Corollary S7 / S6.** With $2a+c=7$ ($|X|=2^7$): the only possibilities are $(z,a,c)\in\{(0,0,7),(1,0,7)\}$. With $2a+c=6$: only $(z,a,c)\in\{(0,0,6),(1,0,6),(2,0,6)\}$. In all surviving cases $X$ is elementary abelian.

*Proof.* $|X|=2^7$: $z=0\Rightarrow a=0$. $1\le z\le4\Rightarrow a=0,c=7\le8-z\Rightarrow z\le1$. $5\le z\le7\Rightarrow a\le1$, $a+c=7-a\ge6>4$. $z=8$: $a+c=7-a\ge5>2$. $|X|=2^6$: same with $c=6\le8-z\Rightarrow z\le2$; $5\le z\le7$: $a+c\ge5>4$; $z=8$: $a+c=6-a\ge4>2$. $\square$ (`checks.out [B]`, `r5s2_nogo_abc.out [b],[c]`: identical tables.)

**Lemma G (geometric model; Blokhuis–Brouwer).** Let $X\le\prod_{i=1}^n\mathbb F_2^{r_i}$ ($r_i\in\{1,2\}$; an elementary $X$ inside a $\mathbb Z_4$-site has $r_i=1$ since $\mathbb Z_4[2]=\{0,2\}$) have $\dim X=m$ and generator matrix $\Gamma$ ($m\times\sum r_i$). Let $L_i\le\mathbb F_2^m$ be the column space of the $i$-th block ($\dim L_i\le r_i$). The word $u\Gamma$ ($u\in\mathbb F_2^m$) vanishes at site $i$ iff $u\perp L_i$. Hence $d(X)\ge\delta$ iff every hyperplane $u^\perp$ ($u\ne0$) contains at most $n-\delta$ of the $L_i$; and $X$ is injective on a site set $T$ iff $\sum_{i\in T}L_i=\mathbb F_2^m$. Enlarging some $L_i$ (for $r_i=2$) to a 2-space containing it preserves "at most $n-\delta$ per hyperplane". $\square$

## 3. Part (b): index-1 and index-2 group-code supports

**Theorem B1.** Every AME(8,4) state has at least 257 nonzero coefficients in every product basis.

*Proof.* By Lemma 1.1, $|\mathrm{supp}\,\psi|\ge256$; if equality held, every $\pi_T|_{\mathrm{supp}\,\psi}$ would be a bijection, so $\mathrm{supp}\,\psi$ would be an $\mathrm{OA}(256,8,4,4)$ of index 1, contradicting Lemma M ($t=4$). $\square$
(This is Bernal's minimal-support result as quoted in the README; here it needs no group structure and no phase analysis. It disposes of the index-1 family of r4s1/r5s2 entirely; r5s2's separate "index-1 $z=0$ (BMS)" enumeration is a consistent but unnecessary check.)

**Theorem B2.** Let $C\subseteq G$ be a coset of a subgroup of order $512$ ($=2\cdot4^4$). No AME(8,4) state $\psi$ has $\mathrm{supp}\,\psi\subseteq C$.

*Proof.* Translating by an element of $G$ (a local permutation unitary) we may assume $C\le G$. By Lemma 1.1, $\pi_T(C)\supseteq\pi_T(\mathrm{supp}\,\psi)=G_T$ for all 4-sets $T$, so by Lemma D the group $A:=C^\perp$ has $|A|=4^8/512=2^7$ and $d(A)\ge5$. By Corollary S7, $A$ is elementary and $z\le1$; through $\mathbb Z_4[2]=\{0,2\}\cong\mathbb F_2\hookrightarrow\mathbb F_2^2$ it is an $\mathbb F_2$-linear (additive) quaternary code of length 8, size $2^7$ ("dimension 3.5") and minimum distance $\ge5$ (Singleton: $=5$). No such code exists:

* **(literature)** Kurz [Kur26, Thm 4.1] states $n_{3.5}(3)=7$, where $n_k(s)$ is the maximal length of an additive quaternary code of dimension $k$ and minimum distance $n-s$ [Kur26, §1, Def. 2.1]; the upper bound $n_{3.5}(3)\le7$ is attributed there to Blokhuis–Brouwer [BB04]. An additive $[8,3.5,5]$ code would give $n_{3.5}(3)\ge8$.
* **(computation 1)** exhaustive enumeration in the model of Lemma G, families "(b) $z=0$" ($m=7$, all $r_i=2$) and "(b) $z=1$" ($r_1=1$): no code. Done twice with unrelated code: `r5s2_nogo_abc.out` (frames 4 / 1, nodes 38,028 / 109) and `aletheia_nogo-index12_enum.out` (255 frame subspaces in 4 orbits / 1, **identical** node counts 38,028 / 109). See §6 for why the enumeration is exhaustive.
* **(computation 2, different route)** By Lemma G at most one $L_i$ has dimension $<2$ (two of them plus any two others span $\le6<7$). Shorten at a site $i$ with $\dim L_i=2$: $A_0=\{x\in A:x_i=0\}$ has dimension 5 and, punctured at $i$, is an additive $(7,2^5,\ge5)$ code $A'$; for $g\in A\setminus A_0$ every word of $g+A_0$ has weight $\ge5$ and is nonzero at $i$, so $g'+A'$ has minimum weight $\ge4$, i.e. $A'$ has covering radius $\ge4$ in $(\mathbb F_2^2)^7$. This contradicts **Lemma C** (§6): every additive $(7,2^5,5)_4$ code has covering radius 3. $\square$

**Theorem B3.** Let $A\le G$, $|A|=256$, and $C=(A+s)\cup(A+t')$. No AME(8,4) state $\psi$ has $\mathrm{supp}\,\psi\subseteq C$.

*Proof.* Translate so that $C=A\cup(A+t)$, $t\notin A$. If $2t\in A$ then $C=A+\langle t\rangle$ is a subgroup of order 512: Theorem B2. (This always happens when $z=0$, as then $G$ has exponent 2.) Otherwise $t+A$ has order 4 in $G/A$ (exponent of $G$ divides 4), and $D:=A+\langle t\rangle$ has order 1024 with $\pi_T(D)\supseteq\pi_T(C)=G_T$ for every 4-set $T$ (Lemma 1.1). By Lemma D, $B:=D^\perp$ has $|B|=2^6$, $d(B)\ge5$; by Corollary S6, $B$ is elementary and $z\in\{1,2\}$ (we have $z\ge1$). Equivalently $C=\varphi^{-1}\{0,1\}$ for $\varphi:D\to D/A\cong\mathbb Z_4$, which is r5s2's family (c). Write $m=6$ and $L_1,\dots,L_8\le\mathbb F_2^6$ as in Lemma G, with $\dim L_i\le1$ on the $z$ $\mathbb Z_4$-sites. By Lemma S(1) and Lemma G, $\sum_{i\in T}L_i=\mathbb F_2^6$ for every 4-set $T$.

*$z=2$* (sites 1, 2 of type $\mathbb Z_4$). For $T=\{1,2,j,k\}$, $3\le j<k\le8$: $6=\dim\sum_{i\in T}L_i\le1+1+2+2$, so $\dim L_1=\dim L_2=1$, $\dim L_j=2$ and the sum is direct. With $P=L_1\oplus L_2$, the images of $L_3,\dots,L_8$ in $\mathbb F_2^6/P\cong\mathbb F_2^4$ are six 2-spaces, pairwise complementary, i.e. six pairwise disjoint lines of $\mathrm{PG}(3,2)$, which need $18>15$ points. Contradiction. (`checks.out [D]`: max 5; also the mixed-alphabet Delsarte LP bound for $\{0,1\}^2\times[4]^6$, $d=5$, is $40<64$, `checks.out [G]`, a numerical cross-check only.)

*$z=1$* (site 1 of type $\mathbb Z_4$).
- *$L_1=0$.* All words vanish at site 1, so $B$ restricted to sites $2..8$ is a code of length 7 over a 4-letter alphabet with $4^3$ words and distance $\ge5$, i.e. an $\mathrm{OA}(4^3,7,4,3)$ of index 1: impossible by Lemma M ($t=3$).
- *$\dim L_1=1$.* **Computer-assisted.** (i) Exhaustive enumeration of family "(c) $z=1$" (which contains both sub-cases): no code; `r5s2_nogo_abc.out` (7 frames, 34,175 nodes) and `aletheia_nogo-index12_enum.out` (127 frame subspaces in 7 orbits, identical 34,175 nodes). (ii) Different route: $B_0=\{b:b_1=0\}$ has dimension 5; punctured at site 1 it is an additive $(7,2^5,\ge5)$ code $B'$, and for $g\in B\setminus B_0$ the coset $g'+B'$ has minimum weight $\ge4$, so $B'$ has covering radius $\ge4$, contradicting Lemma C. $\square$

So (b) holds: no AME(8,4) state, with any phases and magnitudes (indeed with any amplitudes whatsoever on the set), lives on a set of $\le256$ basis words, on a coset of a subgroup of order $\le512$ (orders $\le256$ fall under Theorem B1), or on a union of two cosets of a subgroup of order $4^4$, for any per-site group types. The K22/phase stage of r4s1/r5s2 is never reached.

## 4. Part (c): mixed $\mathbb Z_4/\mathbb Z_2^2$ stabilizer AME(8,4)

**Theorem C.** For every $0\le z\le8$ there is no stabilizer AME(8,4) state whose sites are $z$ $\mathbb Z_4$-Weyl ququarts and $8-z$ qubit pairs ($\mathbb F_4$/$\mathbb Z_2^2$ labels).

*Proof.* By Lemma 1.2, $S\le\prod_iP_i$ has $|S|=4^8=2^{16}$ and $d(S)\ge5$. For a 4-set $T$, the restriction $S\to\prod_{i\in T}P_i$ is injective (kernel supported on $T^c$, weight $\le4$) and $|\prod_{i\in T}P_i|=16^4=2^{16}$, so it is an isomorphism, $S\cong\mathbb Z_4^{2z_T}\times\mathbb Z_2^{4(4-z_T)}$ and $|S[2]|=2^{16-2z_T}$.

*$1\le z\le7$:* there are 4-sets with $z_T=\min(z,4)$ and with $z_T=\max(0,z-4)$, and these numbers differ ($\min(z,4)-\max(0,z-4)=\min(z,4,8-z)\ge1$). Contradiction. (This is r5s2's short argument; it is purely classical: there is no subgroup of $\prod P_i$ of order $2^{16}$ with distance 5. `checks.out [B']`.)

*$z=8$:* $S\le\mathbb Z_4^{16}$ is isotropic for the symplectic form $\langle(a,b),(a',b')\rangle=a'\cdot b-a\cdot b'$ (mod 4), which is nondegenerate, so $|S^\perp|=4^{16}/|S|=|S|$ and $S=S^\perp$. Let $\bar S\le\mathbb F_2^{16}$ be its reduction mod 2 (isotropic for the binary symplectic form, so $|\bar S|\le2^8$). For $x\in\mathbb Z_4^{16}$: $2x\in S=S^\perp\iff2\langle x,s\rangle\equiv0\ (4)\ \forall s\in S\iff\langle\bar x,\bar s\rangle=0\ \forall s$, i.e. $\{\bar x:2x\in S\}=\bar S^{\perp}$; and $\mathrm{wt}(2x)=\mathrm{wt}(\bar x)$. So $\bar S^\perp\subseteq(\mathbb F_2^2)^8$ has $\ge2^{16}/2^8=256$ elements and distance $\ge5$. Distance 5 makes the projection to any 4 sites injective, so $|\bar S^\perp|=256$ and $\bar S^\perp$ is an index-1 $\mathrm{OA}(256,8,4,4)$: contradiction with Lemma M. (r5s2 cites Rains' non-existence of $[[8,0,5]]_2$ instead; the argument above is self-contained.)

*$z=0$:* this is exactly an $\mathbb F_4$ stabilizer (additive) $[[8,0,5]]_4$ code, which does not exist [BMS, §5.2 and Lemma 49]; BMS's stabilizer codes are arbitrary abelian subgroups of the $\mathbb F_4$-Pauli group [BMS, Def. 3, Lemma 4], i.e. include all $\mathbb F_2$-additive ones. **Cited, computer-assisted (Sage, cross-checked in GAP by the authors), not re-verified here.** $\square$

## 5. Part (a): the CWS $((7,4,4))_4$ route

Background: AME(8,4) exists iff a $((7,4,4))_4$ code exists [HG20, Prop. 7], every QMDS code (here $7=1+2\cdot3$) is pure [HG20, Thm 5, due to Rains], and a pure code of distance $\delta$ is a $(\delta-1)$-uniform subspace [HG20, Obs. 1]: every $\phi\in Q$ has maximally mixed 3-party marginals, so by polarization $\langle\phi|E|\phi'\rangle=0$ for all $\phi,\phi'\in Q$ and all Paulis/Weyl operators $E$ with $1\le\mathrm{wt}(E)\le3$. A code $Q$ is *CWS* over a stabilizer state $|S\rangle$ if $Q=\mathrm{span}\{w_j|S\rangle\}$ with word operators $w_j\in\mathcal P$ [CSSZ09] (the standard form $w_j=Z^{c_j}$, $|S\rangle$ a graph state, is a special case).

**Theorem A.** Let $Q$ be a $((7,4,4))_4$ code.
(i) $Q$ is not CWS over a qubit-pair ($\mathbb F_4$/$\mathbb Z_2^2$) stabilizer state with qubit-pair Pauli word operators.
(ii) $Q$ contains no $\mathbb Z_4$ stabilizer state; in particular it is not CWS over a $\mathbb Z_4$ stabilizer state (with any word operators).
Consequently no AME(8,4) state arises from, or gives rise to (via [HG20, Prop. 7, Thm 2]), a CWS code of these types.

*Proof of (i).* For a Pauli $E$ let $\sigma(E)\in\widehat S\cong\mathbb F_2^{14}$ be its syndrome ($EsE^\dagger=(-1)^{\sigma(E)(s)}s$); $\sigma$ is a surjective homomorphism of labels with kernel $S^\perp=S$. For Paulis $E,F$: $\langle S|E^\dagger F|S\rangle\ne0$ iff $\sigma(E)=\sigma(F)$ (if some $s$ anticommutes with $E^\dagger F$, then $\langle S|E^\dagger F|S\rangle=-\langle S|E^\dagger F|S\rangle$; otherwise $E^\dagger F$ is a scalar times an element of $\mathcal S$). Word states with equal syndromes are proportional and with different syndromes orthogonal, so $\dim Q=4$ forces at least three distinct syndromes $c_1,c_2,c_3$ among the words. Purity gives, for all $i,j$ and $1\le\mathrm{wt}(E)\le3$: $0=\langle S|w_i^\dagger Ew_j|S\rangle$, i.e. $\sigma(E)\ne c_i+c_j$. Put $a=c_1+c_2$, $b=c_1+c_3$ (so $a+b=c_2+c_3$): $\{0,a,b,a+b\}\cap\{\sigma(E):1\le\mathrm{wt}E\le3\}=\emptyset$, and $a,b$ are independent. Let $S'=\ker a\cap\ker b\le S$ (index 4, $|S'|=2^{12}$) and $\mathcal S'$ the corresponding subgroup of $\mathcal S$; its common $+1$ eigenspace $Q'$ has dimension $2^{14}/2^{12}=4$ (Lemma 1.2's trace argument). The normalizer labels are $S'^\perp=S+\langle w_a,w_b\rangle$ (where $\sigma(w_a)=a$, $\sigma(w_b)=b$), whose syndromes lie in $\{0,a,b,a+b\}$; hence every nonzero element of $S'^\perp$ has weight $\ge4$. So $Q'$ is a stabilizer $[[7,1,4]]_4$ code (in the sense of [BMS, Def. 7], after the site-local map of [BMS, Cor. 23]), which does not exist [BMS, §5.2]. $\square$
(r4s1 phrased this as "a 3-clique $\{0,a,b\}$ gives an additive $[[7,1,4]]_4$"; the proof above is that argument made explicit. r4s1's extra observation that 30 *sampled* 3-uniform bases have no good syndrome at all is a sampling statement and is not used.)

*Proof of (ii).* Suppose $\phi=|S\rangle\in Q$ is a $\mathbb Z_4$ stabilizer state (in a CWS code every $w_j|S\rangle$ is one, stabilized by $w_j\mathcal Sw_j^\dagger$, which has the same label group). Since $Q$ is pure, $\phi$ is 3-uniform, so $d(S)\ge4$ (Lemma 1.2). As in §4, $S=S^\perp\le\mathbb Z_4^{14}$ and $\bar S^\perp=\{\bar x:2x\in S\}\subseteq\mathbb F_2^{14}$ has all nonzero weights $\ge4$. Extend the isotropic $\bar S$ to a Lagrangian $S''$ ($\bar S\subseteq S''=S''^\perp\subseteq\bar S^\perp$); $S''$ is the label group of a 7-qubit stabilizer state with $d(S'')\ge4$, i.e. a 3-uniform 7-qubit stabilizer state. None exists: AME(7,2) does not exist at all [HGS17]; independently, every stabilizer state is local-Clifford equivalent to a graph state [VDD04] (local Cliffords act site-wise on labels and preserve weights), and an exhaustive check of all $2^{21}$ labelled 7-vertex graphs shows that none has $|u\cup\mathrm{supp}(\Gamma u)|\ge4$ for all $0\ne u$, $|u|\le3$ (`checks.out [E]`: 0 of 2,097,152; same as r4s1's claim). $\square$
(r4s1 reduced to "a pure $[[7,k,4]]_2$"; the Lagrangian extension makes the target the cleaner $[[7,0,4]]_2$. Note the MacWilliams system for a self-dual additive $(7,2^7,4)$ code alone does *not* exclude it — forced enumerator $1,0,0,0,35,42,28,22$ is non-negative and integral, `checks.out [F]` — so the exclusion genuinely uses shadow/Huber–Gühne–Siewert or the exhaustive graph check.)

**Remark (mixed CWS bases; outside the requested scope).** If the base state has $z$ $\mathbb Z_4$-sites and $7-z$ qubit-pair sites ($1\le z\le6$), purity forces $d(S)\ge4$, $|S|=2^{14}$, $S\cong\mathbb Z_4^a\times\mathbb Z_2^{14-2a}$. $S$ injects into $\prod_{i\in U}P_i$ for 4-sets $U$, so $14-a\le16-2\min(z,4)$; and $2S$ is a length-$z$ code over $\{0,2\}^2$ with distance $\ge4$, so $a=0$ ($z\le3$) or $a\le2(z-3)$ (Singleton). This leaves only $z\in\{1,6\}$ (`checks.out [B'']`; agrees with r4s1 (iii)). The cases $z=1,6$ are **open** here.

## 6. Computational audit

### 6.1 Re-run of `analysis/r5s2_nogo_abc.py`
`aletheia_nogo-index12_rerun_r5s2.out`: sha256 `d0ce656e…` (script), `168e4e42…` (`strategies/r5s2.py`, the imported engine), exit 0, 140 s, **all 38 output lines identical** to the archived `r5s2_nogo_abc.out` (timings ignored), `ALL CHECKS PASSED`. (Bookkeeping note from the r5 skeptic stands: the original (8,4) run used the pre-CRLF→LF hash `fbe28e2646`; the mathematics is unaffected.)

### 6.2 Claim-by-claim

| r5s2 output line | Used for | Verified how |
|---|---|---|
| `[lemma1]` max dim of binary $[z,a,\ge5]$ | Lemma P | hand proof (Plotkin averaging) + `checks [A]` |
| `[a]` table of $\log_2\lvert\prod_TP_i[2]\rvert$ | Thm C, $1\le z\le7$ | hand proof (isomorphism-type argument) + `checks [B']` |
| `[b]`, `[c]` surviving $(z,a,c)$ | Cor. S7/S6 | hand proof + `checks [B]` |
| `[enum] (c) z=2` 0 codes | Thm B3 | hand proof (partial spread); LP 40 < 64; aletheia enumerator: 1 frame, 103 nodes, 0 codes (identical counts) |
| `[enum] (c) z=1` 0 codes | Thm B3 | $L_1=0$ by hand (Lemma M); $\dim L_1=1$ **only by computation**: aletheia enumerator 7 orbits/34,175 nodes/0 codes (identical) and Lemma C route |
| `[enum] (b) z=1`, `(b) z=0` 0 codes | Thm B2 | literature [Kur26, BB04]; aletheia enumerator (identical counts 109 and 38,028); Lemma C route |
| `[enum] index-1 z=0` 0 codes | (not needed) | superseded by Thm B1; aletheia enumerator 217 nodes, 0 codes (identical) |
| `CONTROL z=0 m=6` codes exist | non-vacuity | aletheia: first 50 codes found, each verified by brute force ($\lvert B\rvert=64$, $d\ge5$) |
| `[indep] (7,2^6,5)` none | (B3, $L_1=0$) | superseded by Lemma M |
| `[indep] (7,2^5,5)` 80 frame-classes, radii {3} | Lemma C | aletheia enumerator: 63 frame subspaces in 3 orbits, 2,167 nodes, **80** codes, covering radii {3} |
| `[z=2]` partial spread max 5 | B3 $z=2$ | hand + `checks [D]` |
| `[bf]` DFS vs brute force existence, $n=4$ | enumerator sanity | aletheia: stronger exact test (below) |

**Lemma C (computer-assisted).** Every additive (i.e. $\mathbb F_2$-linear) code $X\le(\mathbb F_2^2)^7$ with $|X|=2^5$ and $d(X)\ge5$ has covering radius exactly 3 in $(\mathbb F_2^2)^7$.
Evidence: both enumerators list one representative of every equivalence class (equivalences: site permutations and per-site $\mathrm{GL}(2,2)$, which are weight-preserving bijections of $(\mathbb F_2^2)^7$ and hence preserve covering radius) — 80 representatives in both — and the covering radius of each is computed by brute force over all $4^7$ vectors.

**Why the enumerations are exhaustive** (both implementations, Lemma G model). Distance $\ge5$ on $n$ sites makes any $f=n-4$ sites an information set (a word vanishing on them has weight $\le4$); fix the first $f$ sites as frame. The frame projection of $X$ is an $m$-dimensional $I\le\mathbb F_2^R$, $R=\sum_{i\le f}r_i$; for a fixed basis $K$ of $I$, $X$ is the row space of $[K\,|\,\Gamma_{\rm rest}]$ with $\Gamma_{\rm rest}$ determined by $X$, and only the column spaces $L_i$ of $\Gamma_{\rm rest}$ matter for weights. So enumerating (all $I$) $\times$ (all subspaces $L_i$, $\dim L_i\le r_i$, for the non-frame sites) is exhaustive. Reductions used: (1) the group $\prod_{i\le f}\mathrm{GL}(r_i,2)\rtimes\{\text{permutations of equal-type frame sites}\}$ acting on $I$ — a code equivalence; r5s2 uses a normal form, aletheia computes orbits by applying every group element explicitly (orbit counts agree: 4, 7, 3, 1); (2) non-decreasing subspace index along equal-type non-frame sites (a site permutation). Pruning only removes branches in which some hyperplane already contains 4 of the $L_i$. In the five $n=8$ families all non-frame sites are $\mathbb Z_2^2$-sites.
*Exact validation* (`enum.out [bf]`): for 18 small cases ($n=4,5$, mixed types, including empty families), the set of DFS leaves **without** reductions equals, element by element, the set of configurations $(I,(L_i)_{i>f})$ of all codes obtained by brute force over every $m$-dimensional subspace of $\prod\mathbb F_2^{r_i}$; the reduced DFS agrees on existence (and its leaf counts coincide with r5s2's "DFS frame-classes" in all 11 common cases).

### 6.3 Earlier (r4s1) claims
- r4s1 (a) (longer 2-torsion proof of no mixed stabilizer AME(8,4)): replaced by Theorem C; conclusion confirmed.
- r4s1 (b) "index-2 group supports impossible, via Bierbrauer et al.": confirmed (Thm B2); the precise reference is Blokhuis–Brouwer 2004 as restated by Kurz (Thm 4.1), not Bierbrauer et al.; the latter (Bierbrauer–Marcugini–Pambianco 2021) settles dimensions $\le3$, which is not the needed case.
- r4s1 (c) "family (c) is the only open part": correct reduction; now closed (Thm B3), with the $z=1$, $\dim L_1=1$ case computer-assisted.
- r4s1 CWS (iii) mixed bases $z\in\{1,6\}$ open: still open (Remark in §5).
- r4s1 (8,4) run sampling 564,669 candidates: sampling; not used.

## 7. Gaps and exact trust base

1. **Cited computer-assisted literature (not re-verified):** BMS §5.2 (no $[[7,1,4]]_4$, hence via their Lemma 49 no $[[8,0,5]]_4$). Used for Theorem A(i) and Theorem C ($z=0$ only). BB04 (via [Kur26, Thm 4.1]) used only as one of three supports of Theorem B2.
2. **Own computation without literature backup:** the case $z=1$, $\dim L_1=1$ of Theorem B3, i.e. *there is no $\mathbb F_2$-subspace $B\le\mathbb F_2\times(\mathbb F_2^2)^7$ of dimension 6 with minimum site-distance 5 whose first coordinate is not identically zero* (equivalently Lemma C restricted to what is needed). Evidence: two independent implementations (identical node counts 34,175), two mathematical routes (direct 8-site enumeration; 7-site classification + covering radius), and an exact brute-force validation of the enumerator on small cases. Delsarte's LP does not settle it (LP bound 80 $\ge$ 64; the coset LP for the radius is also feasible), so a referee must accept the computation or redo it (e.g. with a different tool such as an ILP with symmetry breaking, or a classification of additive $[7,2.5,5]_4$ codes from the literature). Closing this gap by hand would require classifying the configurations of 7 lines in $\mathrm{PG}(4,2)$ with at most 2 per solid.
3. **Cited theorems used without computation:** Rains' purity of QMDS codes and the AME/QMDS equivalence [HG20]; HGS17 (with our independent graph check as backup, which itself relies on [VDD04]).
4. **Scope limits:** only per-site product group structures $G=\prod G_i$ with $G_i\in\{\mathbb Z_4,\mathbb Z_2^2\}$; supports contained in one coset of an order-512 subgroup, or in a union of two cosets of an order-256 subgroup, or of size $\le256$. Not covered: unions of $\ge3$ cosets (e.g. of an order-128 group), non-group index-2 OAs, index-$\ge4$ supports (e.g. $B$ an additive $(8,2^6,5)_4$ code with $z=0$, which does exist), CWS over mixed bases with $z\in\{1,6\}$, and non-Pauli word operators in case (i).

## References
- [BB04] A. Blokhuis, A. E. Brouwer, *Small additive quaternary codes*, European J. Combin. 25 (2004) 161–167 (not re-fetched; used via [Kur26]).
- [BMS] S. Ball, E. Moreno, R. Simoens, *Stabiliser codes over fields of even order*, arXiv:2401.06618v2 (Def. 1, 3, 7, 18, Lemma 4, Cor. 23–24, Lemma 49, §5.2 checked in the arXiv HTML, Dec 2026).
- [Bose38] R. C. Bose, *On the application of the properties of Galois fields to the problem of construction of hyper-Graeco-Latin squares*, Sankhyā 3 (1938) 323–338 (classical bound $N(q)\le q-1$; proof reproduced in Lemma M; not re-fetched).
- [CSSZ09] A. Cross, G. Smith, J. Smolin, B. Zeng, *Codeword stabilized quantum codes*, IEEE TIT 55 (2009) 433, arXiv:0708.1021.
- [Del73] P. Delsarte, *Four fundamental parameters of a code and their combinatorial significance*, Inform. Control 23 (1973) 407–438 (only the elementary group case, Lemma D, is used).
- [HG20] F. Huber, M. Grassl, *Quantum codes of maximal distance and highly entangled subspaces*, Quantum 4, 284 (2020), arXiv:1907.07733 (Obs. 1, Thm 2, Thm 5, Prop. 7 checked in arXiv HTML v2).
- [HGS17] F. Huber, O. Gühne, J. Siewert, *Absolutely maximally entangled states of seven qubits do not exist*, PRL 118, 200502 (2017), arXiv:1608.06228.
- [Kur26] S. Kurz, *Optimal additive quaternary codes of dimension 3.5 and 4*, arXiv:2410.07650v4 (Def. 2.1, Thm 4.1 checked in arXiv HTML, Dec 2026).
- [VDD04] M. Van den Nest, J. Dehaene, B. De Moor, *Graphical description of the action of local Clifford transformations on graph states*, PRA 69, 022316 (2004), arXiv:quant-ph/0308151 (abstract checked; the "every stabilizer state is LC-equivalent to a graph state" theorem is used, theorem number not re-checked).
