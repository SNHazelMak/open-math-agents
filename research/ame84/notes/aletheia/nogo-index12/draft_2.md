# AME(8,4): audit and proof of the r5s2 restricted no-go — (a) CWS $((7,4,4))_4$ route, (b) index-1/index-2 group-code supports, (c) mixed $\mathbb Z_4/\mathbb Z_2^2$ stabilizer states

*Aletheia loop, reviser draft 2 (nogo-index12), 2026-12-10. Supersedes draft 1; responds to `review_1.md`. Audits `notes/findings.md` [r4s1], [r5s2], `notes/dead_ends.md`, `analysis/r5s2_nogo_abc.py`, `strategies/r5s2.py`.*

**Nothing here says anything about unrestricted AME(8,4).** Existence of AME(8,4) remains open. Each statement below rules out one restricted family of candidates.

### Changes from draft 1 (review issues 1–6)
1. *Retracted:* the claim that the 80 Lemma-C leaves are "one representative per equivalence class". Two leaves are equivalent (verifier example, §6.2). The enumeration gives **at least one** representative of every class, and that is all the proof uses. A sphere-count lower bound on the radius is now included.
2. Exhaustiveness argument corrected: the frame has $f=n-d_{\min}+1$ sites and pruning uses $n-d_{\min}$, not "4 of the $L_i$" (the draft-1 numbers were the $n=8$ special case). There is now an explicit lemma (Lemma K) showing that a fixed block basis loses no equivalence class.
3. Scope of Theorem A clarified. Words are Pauli/Weyl operators, as in standard CWS. "Any word operators" is retracted. The cyclic Weyl group carries eighth-root scalars.
4. *New:* mixed CWS bases with $z\in\{1,6\}$ are now closed (Lemma A3, an elementary self-duality argument from the review, checked line by line). So **every** mixed $\mathbb Z_4/\mathbb Z_2^2$ Pauli/Weyl CWS base is excluded.
5. The "coset LP is feasible" claim is deleted. The LP numbers are labelled as numerical cross-checks only.
6. The scope of (b) is stated precisely: index 2 means one coset of order 512, or two translates of the **same** order-256 subgroup. Other unions are not covered.

## 0. Claims and trust base

An AME(8,4) state is a unit vector $\psi\in(\mathbb C^4)^{\otimes8}$ whose 4-party marginals are all $I/256$. All statements are invariant under local unitaries.

| # | Statement | Status | Trust base |
|---|---|---|---|
| B1 | No AME(8,4) state has $\le256$ nonzero coefficients in any product basis. | **proved** | elementary (Lemma M, MOLS bound) |
| B2 | No AME(8,4) state is supported in a coset of a subgroup of order 512 of $G=\prod_{i=1}^8G_i$, $G_i\in\{\mathbb Z_4,\mathbb Z_2^2\}$ (any mix, any labelling of the basis by $G_i$). | **proved** | elementary reduction to "no additive $(8,2^7,5)_4$ code". That fact is supported three ways: Blokhuis–Brouwer via Kurz Thm 4.1; exhaustive computation (2 implementations); the Lemma C route (computer). |
| B3 | No AME(8,4) state is supported in $(A+s)\cup(A+t)$ for a **single** subgroup $A\le G$ of order 256. | **proved, computer-assisted in one subcase** | elementary reduction to $z\in\{1,2\}$. The case $z=2$ and the subcase $z=1$, $L_1=0$ are elementary. The subcase $z=1$, $\dim L_1=1$ needs exhaustive computation (2 implementations, 2 mathematical routes). There is no literature cross-check. |
| C | No stabilizer AME(8,4) state with $z$ cyclic-Weyl $\mathbb Z_4$ sites and $8-z$ qubit-pair ($\mathbb Z_2^2\equiv\mathbb F_4$) sites, for $0\le z\le8$. | **proved**. The cases $1\le z\le 8$ are elementary. $z=0$ is cited (Ball–Moreno–Simoens, computer-assisted, not re-verified). | |
| A | No $((7,4,4))_4$ code is a CWS code with Pauli/Weyl word operators over a stabilizer state on any mix of $\mathbb Z_4$ / qubit-pair sites. Hence the standard CWS route cannot produce AME(8,4). | **proved, modulo cited theorems** | QMDS purity (Rains, via Huber–Grassl). $z=0$ uses BMS (no $[[7,1,4]]_4$, computer-assisted, cited). $1\le z\le6$ is elementary (Lemma A3). $z=7$ uses Huber–Gühne–Siewert, also re-checked by an exhaustive graph computation together with Van den Nest–Dehaene–De Moor. |

The variable phases and magnitudes play no role. B1–B3 hold for **arbitrary** complex amplitudes on the given set, because the proofs use only the support. C and A concern stabilizer/CWS objects, whose phases are fixed by the structure.

**Not covered (§7):** unions of $\ge3$ cosets; two cosets of *different* subgroups; any other 512-element support (non-group index-2 OAs); supports of size $>512$; label groups that are not per-site products; CWS codes with non-Pauli word operators; non-CWS $((7,4,4))_4$ codes.

**Scripts** (each output saved next to its script):
- `analysis/aletheia_nogo-index12_rerun_r5s2.py` (+`.out`, `.log`): re-runs `analysis/r5s2_nogo_abc.py` unchanged. Exit 0; 38/38 lines identical (timings ignored); `ALL CHECKS PASSED`.
- `analysis/aletheia_nogo-index12_enum.py` (+`.out`): an independent re-implementation of every exhaustive enumeration, plus an exact brute-force validation.
- `analysis/aletheia_nogo-index12_checks.py` (+`.out`): binary codes, torsion tables, MOLS(4), partial spreads, all $2^{21}$ 7-vertex graphs, numerical LPs.
- `analysis/aletheia_nogo-index12_r2checks.py` (+`.out`, new for draft 2): sphere bound, Weyl phases, Lemma K, partial-spread covering, and a hexacode illustration of Lemma A3.
- Verifier logs: `analysis/aletheia_nogo-index12_verifier*.{py,out}` (independent reruns; includes the non-uniqueness example).

---

## 1. Setting and basic lemmas

**Sites and labels.** Site $i$ carries an abelian group $G_i$ of order 4, either $\mathbb Z_4$ ("cyclic site") or $\mathbb Z_2^2$. Let $z$ be the number of cyclic sites. Fix any bijection between the computational basis of the $i$-th $\mathbb C^4$ and $G_i$. Changing it is a local permutation unitary. Write $G=\prod G_i$, $G_T=\prod_{i\in T}G_i$, and $\pi_T:G\to G_T$ for the projection. For $x$ in a product of groups, $\mathrm{supp}(x)=\{i:x_i\ne0\}$ and $\mathrm{wt}(x)=|\mathrm{supp}(x)|$. For a subgroup $X$, $d(X)=\min_{0\ne x\in X}\mathrm{wt}(x)$.

**Lemma 1.1 (support projections).** If $\psi$ is AME(8,4), then $\pi_T(\mathrm{supp}\,\psi)=G_T$ for every 4-set $T$.

*Proof.* Let $\Psi_T$ be the $256\times256$ matrix $(\psi(y,y'))_{y\in G_T,\,y'\in G_{T^c}}$. Then $\Psi_T\Psi_T^\dagger=\rho_T=I/256$, so no row of $\Psi_T$ vanishes. $\square$

Only surjectivity of $\pi_T$ is used. This is weaker than "strength-4 OA", which would also require uniform fibres. For a group coset $C$ the fibres of $\pi_T|_C$ are automatically uniform (they are cosets of $\ker\pi_T|_C$), so for group supports the two notions coincide.

**Pauli/Weyl operators and stabilizer states.** On a cyclic site, $X|x\rangle=|x+1\rangle$ and $Z|x\rangle=i^x|x\rangle$, so $ZX=iXZ$. The labels are $P_i=\mathbb Z_4^2$ ($X^aZ^b\mapsto(a,b)$). On a qubit-pair site the operators are two-qubit Paulis with labels $P_i=\mathbb F_2^4$. By [BMS, Def. 1, Def. 18, Cor. 23], the $\mathbb F_4$-Pauli group is carried to the two-qubit Pauli group by a fixed single-site unitary that preserves supports. So "$\mathbb F_4$ labels" and "$\mathbb Z_2^2$ labels" agree up to LU.

Let $\mathcal P$ be the group generated by tensor products of these operators **and the scalars $e^{i\pi k/4}$**. The eighth roots are needed. On a cyclic site, $(XZ)^4=-I$ (`r2checks [W]`), so $XZ$ is in no group of $+1$ stabilizers, while $e^{i\pi/4}XZ$ can be. This is the convention of Hostens–Dehaene–De Moor [HDM05, §II.1]. Modulo scalars, $\mathcal P$ is $\prod P_i$. The weight of an operator is the weight of its label.

The commutator of $g,h\in\mathcal P$ is $ghg^{-1}h^{-1}=i^{\beta(\bar g,\bar h)}$, with
$$\beta=\sum_{\text{cyclic }i}(a_i'b_i-a_ib_i')\ +\ 2\sum_{\text{pair }i}\omega_2(\cdot,\cdot)\pmod 4,$$
where $\omega_2$ is the binary symplectic form on $\mathbb F_2^4$. Each summand is a nondegenerate $\mathbb Z_4$-valued (resp. $\{0,2\}$-valued) pairing, so $\beta$ is a perfect pairing $\prod P_i\times\prod P_i\to\mathbb Z_4$. This gives $|Y^\perp|=|\prod P_i|/|Y|$ for every subgroup $Y$.

A *stabilizer state* is the unique (up to scalar) common $+1$ eigenvector $|S\rangle$ of an abelian subgroup $\mathcal S\le\mathcal P$. Its label group is $S\le\prod P_i$.

**Lemma 1.2.** Let $|S\rangle$ be a stabilizer state on $n$ four-dimensional sites. Then:
- (i) $\mathcal S$ contains no scalar $\ne1$, $\mathcal S\to S$ is injective, $|S|=4^n$, and $S=S^\perp$ (with respect to $\beta$).
- (ii) $\rho_T=4^{-|T|}\sum_{g\in\mathcal S,\ \mathrm{supp}\,g\subseteq T}g|_T$. So $|S\rangle$ is $k$-uniform iff $d(S)\ge k+1$.

*Proof.* A scalar $c\ne1$ fixes no nonzero vector. Hence two elements with the same label coincide, and $\mathcal S\to S$ is injective. $P=|\mathcal S|^{-1}\sum_{g\in\mathcal S}g$ is the projector onto the joint $+1$ eigenspace. Every non-scalar element has trace 0, because a factor $X^aZ^b\ne I$ (resp. a non-identity two-qubit Pauli) is traceless. So $1=\mathrm{tr}P=4^n/|\mathcal S|$.

Elements of $\mathcal S$ commute, so $\beta(S,S)=0$ and $S\subseteq S^\perp$. Since $|S^\perp|=16^n/|S|=|S|$, we get $S=S^\perp$.

For (ii), take the partial trace of $P=|S\rangle\langle S|$. Distinct labels give Hilbert–Schmidt-orthogonal operators. $\square$

## 2. Combinatorial lemmas

**Lemma M (index-1 OAs with 4 levels).** For $t\ge2$ there is no $\mathrm{OA}(4^t,t+4,4,t)$ of index 1. Equivalently, there is no code of length $t+4$ over a 4-letter alphabet with $4^t$ words and minimum distance $\ge5$.

*Proof.* Distance $\ge5$ means two words agree in $\le t-1$ places, so the projection to any $t$ coordinates is injective, hence bijective.

Shorten: fix a symbol in the first column, keep those rows, and drop the column. Repeating this reduces to an $\mathrm{OA}(16,6,4,2)$ of index 1. Columns 1 and 2 index a $4\times4$ grid. Columns 3–6 then give four mutually orthogonal Latin squares of order 4.

At most 3 such squares exist [Bose38]. To see this, normalize each square so its first row is $(0,1,2,3)$. The entry in cell $(2,1)$ is nonzero in every square. Two squares cannot share that entry $s$, because the pair $(s,s)$ would then occur twice. So four squares would need four distinct values in $\{1,2,3\}$. $\square$ (`checks [C]`: 576 Latin squares, maximum MOLS family size 3.)

**Lemma P.** A binary linear $[z,a]$ code with all nonzero weights $\ge5$ has $a\le g(z)$, where $g(z)=0$ for $z\le4$, $g(z)=1$ for $5\le z\le7$, and $g(8)=2$.

*Proof.* A coordinate that is not identically zero is nonzero on exactly half the words. So $5(2^a-1)\le2^{a-1}z$. $\square$ (`checks [A]`; `r5s2 [lemma1]`.)

**Lemma D (group case of Delsarte duality).** Let $C\le G$ and $C^\perp=\{\chi\in\widehat G:\chi|_C=1\}$, where $\widehat G=\prod\widehat{G_i}$ and $\widehat{G_i}\cong G_i$. Then $|C^\perp|=|G|/|C|$, and $\pi_T(C)=G_T$ iff no $\chi\ne1$ in $C^\perp$ has $\mathrm{supp}\,\chi\subseteq T$. In particular, $\pi_T(C)=G_T$ for all 4-sets $T$ iff $d(C^\perp)\ge5$.

*Proof.* The characters supported in $T$ are exactly $\chi_T\circ\pi_T$. Such a character lies in $C^\perp$ iff $\chi_T$ is trivial on $\pi_T(C)$. A proper subgroup is annihilated by some nontrivial character. $\square$

This is the group case of Delsarte's "strength $t$ $\Leftrightarrow$ dual distance $\ge t+1$" [Del73, Thm 4.5]. Only the elementary case above is used.

**Lemma S.** Let $H=\prod_{i=1}^8H_i$ with $H_i\in\{\mathbb Z_4,\mathbb Z_2^2\}$ and $z$ cyclic factors. Let $X\le H$ with $d(X)\ge5$ and $X\cong\mathbb Z_4^a\times\mathbb Z_2^c$. Then:
1. $X\to H_T$ is injective for every 4-set $T$.
2. $a+c\le8-\min(z,4)$.
3. $2X\cong$ a binary $[z,a]$ code with nonzero weights $\ge5$, so $a\le g(z)$.
4. If $z=8$, then $X[2]$ is a binary $[8,a+c,\ge5]$ code, so $a+c\le 2$.

*Proof.*
1. The kernel is supported on $T^c$, so its elements have weight $\le4$.
2. $X[2]$, of order $2^{a+c}$, injects into $H_T[2]$, of order $2^{8-z_T}$. Choose $T$ with $z_T=\min(z,4)$.
3. $2X\subseteq\prod_{\text{cyclic}}\{0,2\}$ and $|2X|=2^a$. Apply Lemma P.
4. Apply Lemma P to $X[2]$. $\square$

**Corollary S7/S6.**
- If $|X|=2^7$, then $(z,a,c)\in\{(0,0,7),(1,0,7)\}$.
- If $|X|=2^6$, then $(z,a,c)\in\{(0,0,6),(1,0,6),(2,0,6)\}$.

In every case $X$ is elementary abelian. (Case check as in draft 1; `checks [B]` and `r5s2 [b],[c]` give identical tables.)

**Lemma G (geometric model; Blokhuis–Brouwer).** Let $X\le\prod_{i=1}^n\mathbb F_2^{r_i}$ with $r_i\in\{1,2\}$ and $\dim X=m$. An elementary $X$ meets a cyclic site only in $\{0,2\}$, so $r_i=1$ there. Let $\Gamma$ be a generator matrix, with blocks $\Gamma_i$ ($m\times r_i$), and let $L_i=\mathrm{col}(\Gamma_i)\le\mathbb F_2^m$. Then:
- The word $u\Gamma$ vanishes at site $i$ iff $u\perp L_i$.
- Hence $d(X)\ge\delta$ iff every hyperplane $u^\perp$ ($u\ne0$) contains at most $n-\delta$ of the $L_i$, counted with multiplicity and including zero spaces.
- $X$ is injective on a set $T$ of sites iff $\sum_{i\in T}L_i=\mathbb F_2^m$. $\square$

**Lemma K (block bases are immaterial).** Let $M,M'$ be $m\times r$ binary matrices with $\mathrm{col}(M)=\mathrm{col}(M')$. Then $M'=Mg$ for some $g\in\mathrm{GL}(r,2)$. Consequently, codes whose generator matrices differ only by the choice of block $\Gamma_i$ with a given column space $L_i$ are equivalent under a per-site $\mathrm{GL}(r_i,2)$. Such an equivalence is a weight-preserving bijection of $\mathbb F_2^{r_i}$, so it preserves minimum distance and covering radius.

*Proof.* View $M,M'$ as linear maps $\mathbb F_2^r\to\mathbb F_2^m$, $x\mapsto Mx$ (column vectors). Both have image $L$, and their kernels $N,N'$ have equal dimension $r-\dim L$.
1. Choose bases $n_1,\dots,n_k$ of $N$ and $n'_1,\dots,n'_k$ of $N'$.
2. Choose vectors $c_j$ whose images under $M$ form a basis $\ell_1,\dots,\ell_s$ of $L$. Choose $c'_j$ with $M'c'_j=\ell_j$.
3. Then $\{c_j,n_j\}$ and $\{c'_j,n'_j\}$ are bases of $\mathbb F_2^r$.
4. The linear map $h$ with $h(c'_j)=c_j$ and $h(n'_j)=n_j$ is invertible and satisfies $M\circ h=M'$.

Hence $M'=Mg$ with $g$ the matrix of $h$. $\square$ (Exhaustively confirmed for $m\in\{3,4\}$, $r\in\{1,2\}$: `r2checks [K]`.)

## 3. Part (b): index-1 and index-2 group supports

**Scope.** "Index 1" means $|\mathrm{supp}\,\psi|\le256$, with any support. "Index 2" means $\mathrm{supp}\,\psi$ is contained in either a coset of a subgroup of order $512=2\cdot4^4$, or a union of two cosets of **one** subgroup $A$ of order $256$. For both, $G=\prod G_i$ with arbitrary per-site types.

**Theorem B1.** Every AME(8,4) state has at least 257 nonzero coefficients in every product basis.

*Proof.* By Lemma 1.1, $|\mathrm{supp}\,\psi|\ge256$. If equality held, every $\pi_T$ would be bijective on the support, giving an index-1 $\mathrm{OA}(256,8,4,4)$. That contradicts Lemma M with $t=4$. $\square$

This makes r5s2's "index-1 $z=0$" enumeration (217 nodes, 0 codes, reproduced) unnecessary.

**Theorem B2.** Let $C\subseteq G$ be a coset of a subgroup of order 512. No AME(8,4) state has support in $C$.

*Proof.* Translate (a local permutation) so that $C\le G$. By Lemma 1.1, $\pi_T(C)=G_T$ for all 4-sets $T$. By Lemma D, $A:=C^\perp$ has $|A|=2^7$ and $d(A)\ge5$. By Corollary S7, $A$ is elementary and $z\le1$. So $A$ is an $\mathbb F_2$-linear (additive) quaternary code with length 8, $2^7$ words (dimension 3.5), and minimum distance $\ge5$ (in fact $=5$ by Singleton). No such code exists, by any of three independent supports:

- **Literature.** [Kur26, Thm 4.1] states $n_{3.5}(3)=7$. Here $n_k(s)$ is the maximal length of an additive quaternary code of dimension $k$ and minimum distance $n-s$ [Kur26, Def. 2.1]. The upper bound is attributed to [BB04]. A code $[8,3.5,5]$ would give $n_{3.5}(3)\ge8$.
- **Computation 1.** Exhaustive search in the model of Lemma G for the families "(b) $z=0$" ($m=7$, all $r_i=2$) and "(b) $z=1$" ($r_1=1$) finds no code. This was done twice with unrelated code: `r5s2_nogo_abc.out` and `aletheia_nogo-index12_enum.out`, with identical node counts (38,028 and 109). Exhaustiveness is proved in §6.
- **Computation 2 (different route).** By Lemma G, at most one $L_i$ has $\dim<2$: two such spaces together with any two others span at most $6<7$ dimensions, contradicting injectivity on 4 sites. Pick a site $i$ with $\dim L_i=2$. Shortening at $i$ gives $A_0=\{x\in A:x_i=0\}$ of dimension 5, which punctures to an additive $(7,2^5,\ge5)$ code $A'$. For $g\in A\setminus A_0$, every word of $g+A_0$ has weight $\ge5$ and is nonzero at site $i$. So the coset $g'+A'$ has minimum weight $\ge4$, and the covering radius of $A'$ is $\ge4$. That contradicts Lemma C (§6.3). $\square$

**Theorem B3.** Let $A\le G$ with $|A|=256$, and let $C=(A+s)\cup(A+t')$. No AME(8,4) state has support in $C$.

*Proof.* Translate so that $C=A\cup(A+t)$ with $t\notin A$.

If $2t\in A$, then $C=A+\langle t\rangle$ is a subgroup of order 512 and Theorem B2 applies. This always happens when $z=0$.

Otherwise $t$ has order 4 modulo $A$. Set $D=A+\langle t\rangle$, of order 1024. Then $\pi_T(D)\supseteq\pi_T(C)=G_T$ for all $T$. By Lemma D, $B=D^\perp$ has $|B|=2^6$ and $d(B)\ge5$. By Corollary S6, $B$ is elementary and $z\in\{1,2\}$. (This is r5s2's family (c).) Take $m=6$ and the $L_i\le\mathbb F_2^6$ of Lemma G, with $\dim L_i\le1$ on cyclic sites. Then $\sum_{i\in T}L_i=\mathbb F_2^6$ for every 4-set $T$.

*Case $z=2$* (cyclic sites 1 and 2). For $T=\{1,2,j,k\}$ we have $6\le1+1+2+2$. So $\dim L_1=\dim L_2=1$, $\dim L_j=2$, and the sum is direct. Modulo $P=L_1\oplus L_2$, the spaces $L_3,\dots,L_8$ become six pairwise complementary 2-spaces in $\mathbb F_2^4$, i.e. six pairwise disjoint lines of $\mathrm{PG}(3,2)$. These need 18 points, but $\mathrm{PG}(3,2)$ has only 15. (`checks [D]`, `r2checks [P]`: the maximum is 5. The numerical Delsarte LP value $40<64$ in `checks [G]` is a cross-check only.)

*Case $z=1$* (cyclic site 1).
- *Subcase $L_1=0$.* $B$ restricted to sites $2,\dots,8$ is a length-7 code with $4^3$ words and distance $\ge5$, contradicting Lemma M with $t=3$.
- *Subcase $\dim L_1=1$.* **Computer-assisted, two routes.**
  1. Exhaustive search of family "(c) $z=1$", which contains both subcases, finds no code. Both implementations agree, with 34,175 nodes each.
  2. $B_0=\{b:b_1=0\}$ has dimension 5 and punctures to an additive $(7,2^5,\ge5)$ code $B'$. For $g\in B\setminus B_0$, the coset $g'+B'$ has minimum weight $\ge4$, contradicting Lemma C. $\square$

So no AME(8,4) state with **any** amplitudes lives on such a set. The phase/K22 stage of r4s1/r5s2 is never reached.

## 4. Part (c): mixed stabilizer AME(8,4)

**Theorem C.** For no $0\le z\le8$ is there a stabilizer AME(8,4) state with $z$ cyclic-Weyl sites and $8-z$ qubit-pair sites.

*Proof.* By Lemma 1.2, $|S|=2^{16}$ and $d(S)\ge5$. For each 4-set $T$, the map $S\to\prod_{i\in T}P_i$ is injective (its kernel has weight $\le4$) between groups of order $2^{16}$, so it is an isomorphism. Hence $|S[2]|=2^{16-2z_T}$.

*Case $1\le z\le7$.* Some 4-sets have $z_T=\min(z,4)$ and others have $z_T=\max(0,z-4)$, and these values differ. Contradiction. (`checks [B']`.)

*Case $z=8$.* By Lemma 1.2, $S=S^\perp$. Let $\bar S$ be the reduction mod 2. Then $2x\in S\iff\langle\bar x,\bar s\rangle_2=0$ for all $s$, so $\{\bar x:2x\in S\}=\bar S^\perp$, and $\mathrm{wt}(2x)=\mathrm{wt}(\bar x)$. Since $\bar S$ is isotropic, $|\bar S|\le2^8$, so $|\bar S^\perp|\ge256$ and $\bar S^\perp$ has distance $\ge5$. That forces an index-1 $\mathrm{OA}(256,8,4,4)$, contradicting Lemma M.

*Case $z=0$.* This is an additive $[[8,0,5]]_4$ code, which does not exist [BMS, §5.2, Lemma 49]. BMS stabilizers are arbitrary abelian subgroups of the Pauli group without $-I$ [BMS, Def. 3, Lemma 4], so additive codes are included. **Cited, computer-assisted, not re-verified.** $\square$

## 5. Part (a): the CWS $((7,4,4))_4$ route

**Background.**
- AME(8,4) exists iff a $((7,4,4))_4$ code exists [HG20, Prop. 7].
- QMDS codes are pure [HG20, Thm 5, Rains].
- A pure code of distance 4 is a 3-uniform subspace [HG20, Obs. 1]. So $\langle\phi|E|\phi'\rangle=0$ for all $\phi,\phi'\in Q$ and every Pauli/Weyl $E$ with $1\le\mathrm{wt}E\le3$.

**Definition (scope).** $Q$ is *CWS over $|S\rangle$* if $Q=\mathrm{span}\{w_j|S\rangle\}$ with **word operators $w_j\in\mathcal P$** [CSSZ09]. Each $w_j|S\rangle$ is then the stabilizer state of $w_j\mathcal Sw_j^\dagger$. That group has the same label group $S$, since conjugation by $\mathcal P$ only changes scalars. Arbitrary word unitaries are **not** covered: without further hypotheses they could map the base to any orthonormal basis of $Q$.

**Theorem A.** Let $Q$ be a $((7,4,4))_4$ code. $Q$ is not CWS (with Pauli/Weyl words) over a stabilizer state with $z$ cyclic sites and $7-z$ qubit-pair sites, for any $0\le z\le7$. Moreover, for $1\le z\le7$, $Q$ contains no stabilizer state of that type at all.

*Reduction.* For $z\ge1$ it suffices to show that **no 3-uniform stabilizer state of that type exists** (Lemmas A2 and A3). Indeed, any word state lies in $Q$, is a stabilizer state of the same type, and is 3-uniform because $Q$ is pure (Lemma 1.2: $d(S)\ge4$).

**Lemma A1 ($z=0$).** *Proof.*
1. For a Pauli $E$ let $\sigma(E)\in\widehat S\cong\mathbb F_2^{14}$ be its syndrome. Then $\sigma$ is surjective with kernel $S^\perp=S$. Also $\langle S|E^\dagger F|S\rangle\ne0$ iff $\sigma(E)=\sigma(F)$.
2. Word states with equal syndromes are proportional, and those with different syndromes are orthogonal. Since $\dim Q=4$, there are at least 4 distinct word syndromes. Take three of them, $c_1,c_2,c_3$.
3. Purity gives $\sigma(E)\ne c_i+c_j$ whenever $1\le\mathrm{wt}E\le3$. With $a=c_1+c_2$ and $b=c_1+c_3$ (independent), no Pauli of weight 1–3 has syndrome in $\{0,a,b,a+b\}$.
4. Let $S'=\ker a\cap\ker b$, so $|S'|=2^{12}$. Its joint eigenspace has dimension 4. Its normalizer labels are $S'^\perp=\sigma^{-1}\langle a,b\rangle$, and all of them have weight $0$ or $\ge4$.
5. So there is a stabilizer $[[7,1,4]]_4$ code [BMS, Def. 7; Cor. 23], which does not exist [BMS, §5.2]. $\square$

(This is r4s1's "3-clique" argument made explicit. r4s1's 30-sample observation is sampling only and is not used.)

**Lemma A2 ($z=7$).** There is no 3-uniform cyclic-Weyl stabilizer state on 7 ququarts.

*Proof.* By Lemma 1.2, $S=S^\perp\le\mathbb Z_4^{14}$ and $d(S)\ge4$. As in §4, $\bar S^\perp=\{\bar x:2x\in S\}\subseteq\mathbb F_2^{14}$ has all nonzero weights $\ge4$. Extend $\bar S$ to a Lagrangian $S''$ with $\bar S\subseteq S''\subseteq\bar S^\perp$. Then $S''$ is a 3-uniform 7-qubit stabilizer state, which does not exist [HGS17].

Independent check: every stabilizer state is LC-equivalent to a graph state [VDD04, §III, Thm 1], and none of the $2^{21}$ labelled 7-vertex graphs is 3-uniform (`checks [E]`). The MacWilliams identities alone do not exclude it (`checks [F]`). $\square$

**Lemma A3 ($1\le z\le6$; new in draft 2).** There is no 3-uniform stabilizer state on $z$ cyclic and $7-z$ qubit-pair sites.

*Proof.* Let $S$ be the label group. By Lemma 1.2, $|S|=2^{14}$, $S=S^\perp$ (for $\beta$), and $d(S)\ge4$. Write $S\cong\mathbb Z_4^a\times\mathbb Z_2^{14-2a}$.

*Step 1 (size inequalities).* For a 4-set $U$, $S\to\prod_{i\in U}P_i$ is injective, since its kernel has weight $\le3$. Then $|S[2]|=2^{14-a}\le|\prod_UP_i[2]|=2^{16-2z_U}$. Taking $z_U=\min(z,4)$ gives $a\ge 2\min(z,4)-2$. Also $2S$ is a length-$z$ code over the 4-element alphabet $\{0,2\}^2$ with $2^a$ words and distance $\ge4$. So $a=0$ if $z\le3$, and $a\le2(z-3)$ by Singleton. Only $z=1$ (with $a=0$) and $z=6$ (with $a=6$) survive (`checks [B'']`).

*Step 2 (self-duality).* Let $V=(\mathbb F_2^2)^z$ and let $R\le V$ be the reduction mod 2 of the cyclic coordinates of $S$. For $v\in V$ let $e(v)$ be the label with cyclic coordinates $2v$ and zeros elsewhere. Then:
- $2S=e(R)$, so $\dim R=a$.
- For $s\in S$ with cyclic part $c$: $\beta(e(v),s)=2\,\omega_2(v,\bar c)\pmod 4$. Since $S=S^\perp$, it follows that $e(v)\in S\iff v\in R^\perp$ (binary symplectic perp in $V$).
- $R$ is isotropic. For $s,t\in S$, $0=\beta(s,t)\bmod2=\omega_2(\bar c_s,\bar c_t)$, because the qubit-pair terms are even.

*Case $z=1$.* Here $a=0$, so $R=0$ and $R^\perp=V$. Every $e(v)$ lies in $S$, and $e(v)$ with $v\ne0$ has weight 1. This contradicts $d(S)\ge4$.

*Case $z=6$* (cyclic sites $1..6$, qubit-pair site 7). Here $\dim R=6=\tfrac12\dim V$, and $R$ is isotropic, so $R=R^\perp$. $R$ has site distance $\ge4$, because $e(R)=2S\subseteq S$.

The group $S[2]$ consists of the $s$ with even cyclic part and has dimension $14-a=8$. The kernel of its projection to site 7 is $\{e(v)\in S\}=e(R^\perp)=e(R)$, of dimension 6. So there is $s\in S[2]$ with $s_7\ne0$. Write its cyclic part as $2x$ with $x\in V$.

In $V/R$ (dimension 6), let $U_i$ be the image of the $i$-th coordinate 2-space. Any three $U_i$ form a direct sum: a nontrivial relation would give a nonzero word of $R$ of weight $\le3$. Hence each $U_i$ has dimension 2, and $U_i\oplus U_j\oplus U_k=V/R$.

In $(V/R)/U_1\cong\mathbb F_2^4$, the images of $U_2,\dots,U_6$ are five 2-spaces that intersect pairwise trivially. They contain $5\cdot3=15$ nonzero vectors, so they cover $\mathbb F_2^4\setminus0$ (`r2checks [P]`). So every class of $V/R$ lies in $U_1+U_j$ for some $j$, i.e. it is represented by a vector supported on $\le2$ sites. Choose $r\in R$ with $\mathrm{wt}(x+r)\le2$.

Now $e(r)\in S$ (since $r\in R=R^\perp$), so $s+e(r)\in S$. Its cyclic part is $2(x+r)$, of weight $\le2$, and it is nonzero at site 7. So it is a nonzero element of weight $\le3$, contradicting $d(S)\ge4$. $\square$

The hexacode illustrates the mechanism: it is an $R$ with $R=R^\perp$ and distance 4, and its covering radius in $(\mathbb F_2^2)^6$ is 2 (`r2checks [H]`).

*Proof of Theorem A.*
- $z=0$: Lemma A1.
- $1\le z\le7$: the reduction, then Lemma A3 ($z\le6$) or Lemma A2 ($z=7$).

The last sentence of the theorem holds because any stabilizer state in $Q$ is 3-uniform. $\square$

## 6. Computational audit

### 6.1 Re-run of `analysis/r5s2_nogo_abc.py`
`aletheia_nogo-index12_rerun_r5s2.out` records:
- sha256 of the script `d0ce656e…`, of `strategies/r5s2.py` `168e4e42…`, and of the archived `.out` `f372d48e…`.
- Exit 0, 140 s, 38/38 lines identical (timings ignored), `ALL CHECKS PASSED`.

The verifier independently reran it with the same result (`verifier_r5s2.out`). Line `[a]` of r5s2 is the mixed *stabilizer* torsion table (Theorem C), not a CWS computation.

### 6.2 Claim-by-claim

| r5s2 output | Used for | Verified how |
|---|---|---|
| `[lemma1]` | Lemma P | hand proof + `checks [A]` |
| `[a]` | Thm C, $1\le z\le7$ | hand proof + `checks [B']` |
| `[b]`, `[c]` | Cor. S7/S6 | hand proof + `checks [B]` |
| `(c) z=2` 0 codes | Thm B3 | hand proof (partial spread); enum: 103 nodes, 0 codes (identical) |
| `(c) z=1` 0 codes | Thm B3 | $L_1=0$ by hand; $\dim L_1=1$ **only by computation**: enum, 7 frame orbits / 34,175 nodes / 0 codes (identical); Lemma C route |
| `(b) z=1`, `(b) z=0` 0 codes | Thm B2 | [Kur26]/[BB04]; enum (109 / 38,028 nodes, identical); Lemma C route |
| `index-1 z=0` | not needed | Thm B1; enum 217 nodes, 0 codes |
| `CONTROL` | non-vacuity | enum: 50 codes, each brute-force verified |
| `[indep] (7,2^6,5)` none | not needed | Lemma M |
| `[indep] (7,2^5,5)` 80 leaves, radii {3} | Lemma C | enum: 3 frame orbits, 2,167 nodes, 80 leaves, radii {3}. **The 80 leaves are not pairwise inequivalent** (see below). |
| `[z=2]` partial spread max 5 | B3 $z=2$ | hand + `checks [D]` + `r2checks [P]` |
| `[bf]` small brute-force checks | enumerator sanity | enum `[bf]`: exact leaf-set equality in 18 cases |

**Non-uniqueness (verifier).** Leaves 0 and 1 of the $(7,2^5,5)$ enumeration are equivalent:
- Both have frame key $(1,4,10,16,34)$.
- Their site subspaces are $(32,75,91,107,134,151,178)$ and $(\dots,181)$.
- The map $T:1,2,4,8,16\mapsto3,1,5,16,24$ together with the site permutation $(0,2,3,1,4,6,5)$ identifies them (`verifier.out`).

So r5s2's label "80 frame-classes" and draft 1's "one representative per class" are both wrong. The correct statement is "at least one leaf per class". The true number of classes is not determined here and is not needed.

### 6.3 Exhaustiveness of the enumerations, and Lemma C

**Setup.** Consider codes $X\le\prod_{i=1}^n\mathbb F_2^{r_i}$ of dimension $m$ with $d(X)\ge d_{\min}$. Put $f=n-d_{\min}+1$ and $\mathrm{cap}=n-d_{\min}$. The values used are:
- $n=8$, $d_{\min}=5$: $f=4$, $\mathrm{cap}=3$.
- Lemma C ($n=7$, $d_{\min}=5$): $f=3$, $\mathrm{cap}=2$.

**Claim.** Every such $X$ is equivalent, under site permutations and per-site $\mathrm{GL}(r_i,2)$, to the code of some DFS leaf.

*Proof.*
1. Any $f$ sites form an information set. A nonzero word vanishing on them has weight $\le n-f<d_{\min}$, so no such word exists. Take the first $f$ sites as the frame.
2. The frame projection $I$ of $X$ is an $m$-dimensional subspace of $\mathbb F_2^{R}$, with $R=\sum_{i\le f}r_i$. Fix the RREF basis $K$ of $I$. Since the frame projection is injective, there is a unique generator matrix $[K\,|\,\Gamma_{\rm rest}]$ of $X$. The frame column spaces $L_i$ ($i\le f$) are determined by $K$.
3. Reduction 1 (frame orbits): the group $\prod_{i\le f}\mathrm{GL}(r_i,2)$, together with permutations of equal-type frame sites, acts on the candidates for $I$. Each element of this group is a code equivalence. So $I$ may be replaced by its orbit representative. r5s2 computes the representative by a normal form; `enum.py` computes it by applying every group element. The orbit counts agree: (c) $z=2$: 1, (c) $z=1$: 7, (b) $z=1$: 1, (b) $z=0$: 4, index-1: 1, and Lemma C: 3.
4. For a non-frame site $i$, the DFS enumerates **every** subspace $L_i$ with $\dim L_i\le r_i$, and builds the block from a fixed basis of $L_i$, padded with zero columns. The true block $\Gamma_i$ has the same column space, so by Lemma K the resulting code is equivalent to $X$ via $\mathrm{GL}(r_i,2)$ on site $i$.
5. Reduction 2: among non-frame sites of equal type, the subspace indices are taken non-decreasing (a site permutation).
6. Pruning: by Lemma G, $d\ge d_{\min}$ iff no hyperplane contains $\mathrm{cap}+1$ of the $L_i$ (counted with multiplicity, including zero spaces). The search rejects a frame, or a branch, exactly when some hyperplane already contains $\mathrm{cap}+1$ of them. Both implementations use $\mathrm{cap}=n-d_{\min}$ (`enum.py`: `cap = n - dmin`, `f = n - dmin + 1`).

Draft 1 stated the $n=8$ values ($f=n-4$, "4 of the $L_i$") as if they were general; that wording is corrected here. $\square$

*Exact validation (`enum.out [bf]`).* In 18 small cases (mixed types, $n=4,5$), the set of DFS leaves **without** reductions equals, element by element, the set of configurations $(I,(L_i)_{i>f})$ of all codes found by brute force over every subspace. The reduced DFS agrees on existence. In the 11 cases shared with r5s2, the reduced leaf counts also match.

**Lemma C (computer-assisted).** Every additive code $X\le(\mathbb F_2^2)^7$ with $|X|=2^5$ and $d(X)\ge5$ has covering radius exactly 3.

*Proof.*
- *Lower bound (no computation).* $32\cdot|B_2|=32(1+7\cdot3+\binom72\cdot9)=6752<4^7$, so the radius is $\ge3$ (`r2checks [S]`).
- *Upper bound (computation).* By the Claim, $X$ is equivalent to one of the 80 leaves of the $(7,2^5,5)$ enumeration. Each equivalence is a site permutation composed with per-site $\mathrm{GL}(2,2)$, which is an isometry of $(\mathbb F_2^2)^7$ for site distance. Each leaf's radius, computed by brute force over all $4^7$ vectors, is 3 (`enum.out [lemmaC]`; r5s2 `[indep]` agrees). $\square$

Only "radius $\le3$" is used in B2/B3. Note that the two computations of the radius are independent *implementations* of the same frame method. The shortening route of B2/B3 is a different *mathematical* route from the direct 8-site enumeration.

### 6.4 Earlier r4s1 claims
- r4s1 (a): replaced by Theorem C.
- r4s1 (b), "via Bierbrauer et al.": the conclusion holds, but the correct reference is [BB04] via [Kur26, Thm 4.1]. The Bierbrauer–Marcugini–Pambianco classifications are not needed.
- r4s1 (c): closed by B3; the case $z=1$, $\dim L_1=1$ is computer-assisted.
- r4s1 CWS (iii), mixed $z\in\{1,6\}$: **now closed** by Lemma A3.
- r4s1 sampling runs: not used.

## 7. Gaps and exact trust base

1. **Cited computer-assisted literature, not re-verified.**
   - [BMS, §5.2] (no $[[7,1,4]]_4$; via Lemma 49, no $[[8,0,5]]_4$) is used for Theorem A, $z=0$, and Theorem C, $z=0$. The statement and hypotheses were checked in arXiv v2. The Sage/GAP classification was not rerun.
   - [BB04] (via [Kur26]) is only one of three supports for B2.
2. **Own computation with no literature backup:** B3, case $z=1$, $\dim L_1=1$. Precisely: there is no 6-dimensional $B\le\mathbb F_2\times(\mathbb F_2^2)^7$ with site distance 5 and nonzero first coordinate. The evidence is:
   - two implementations with identical node counts (34,175);
   - two mathematical routes (direct 8-site search; Lemma C combined with shortening);
   - exact brute-force validation of the search method on small cases;
   - a proof of exhaustiveness (§6.3).

   The numerical Delsarte LP bound for this case is 80, which exceeds the required 64, so the LP does not exclude it. One way, but not the only way, to remove the computation would be a hand classification of configurations of 7 lines in $\mathrm{PG}(4,2)$ with at most 2 per solid. Another would be an independent solver (e.g. ILP or SAT).
3. **Cited theorems without computation:**
   - Rains' QMDS purity and the AME/QMDS equivalence [HG20];
   - [HGS17], backed by the graph computation together with [VDD04];
   - Bose's MOLS bound, whose proof is reproduced.
4. **Scope limits:**
   - Per-site product groups only.
   - Index 2 means one coset of order 512, or two cosets of the same order-256 subgroup.
   - Not covered: unions of $\ge3$ cosets (e.g. of an order-128 subgroup); two cosets of different subgroups; non-group index-2 OAs; index $\ge4$ supports (e.g. $z=0$ with an additive $(8,2^6,5)_4$ dual, which exists by the CONTROL run); CWS codes with non-Pauli/Weyl words; non-CWS $((7,4,4))_4$ codes.

## References
- [BB04] A. Blokhuis, A. E. Brouwer, *Small additive quaternary codes*, European J. Combin. 25 (2004) 161–167 (used via [Kur26]).
- [BMS] S. Ball, E. Moreno, R. Simoens, *Stabiliser codes over fields of even order*, arXiv:2401.06618v2 (Def. 1, 3, 7, 18; Lemma 4; Cor. 23–24; Lemma 49; §5.2).
- [Bose38] R. C. Bose, Sankhyā 3 (1938) 323–338.
- [CSSZ09] A. Cross, G. Smith, J. Smolin, B. Zeng, IEEE TIT 55 (2009) 433, arXiv:0708.1021.
- [Del73] P. Delsarte, *Four fundamental parameters of a code and their combinatorial significance*, Inform. Control 23 (1973) 407–438, Thm 4.5.
- [HDM05] E. Hostens, J. Dehaene, B. De Moor, PRA 71, 042315 (2005), arXiv:quant-ph/0408190, §II.1.
- [HG20] F. Huber, M. Grassl, Quantum 4, 284 (2020), arXiv:1907.07733 (Obs. 1, Thm 2, Thm 5, Prop. 7).
- [HGS17] F. Huber, O. Gühne, J. Siewert, *Absolutely maximally entangled states of seven qubits do not exist*, PRL 118, 200502 (2017), arXiv:1608.06228.
- [Kur26] S. Kurz, arXiv:2410.07650v4 (Def. 2.1, Thm 4.1).
- [VDD04] M. Van den Nest, J. Dehaene, B. De Moor, PRA 69, 022316 (2004), arXiv:quant-ph/0308151, §III, Thm 1.
