# Round 5, NO track — draft 1

**Status: no proof, no closure of an open sub-case.** This draft does three things.

1. It defines three subspaces of $M/D\cong C_2^2$ that are intrinsic to the triple $(P,M,N)$ (Lemmas 1–3). It proves that every automorphism of $P$ stabilising $M$ and $N$ preserves them (Lemma 4). Consequently, when one of them is a line, symmetry can give at most a $2+1$ pattern among the $G_v$, never a $3$-cycle (Corollary 5).
2. It identifies the odd overgroup empirically: **the odd line is the centraliser line $c(P)=C_M(D)D/D$.** This holds in every near-miss amalgam (4 candidates, 272 marked pairs) and in every small configuration where $c(P)$ is a line (1,160 configurations of order $128$, no exception). See Conjecture 6 and §3.
3. It records what remains to be proved and why the obvious routes fail (§4). There is no progress on the $M'\cong C_4$ sub-case.

Notation is that of `aletheia/CONTEXT.md`, restricted to Case 2: $P=MN$, $D=M\cap N$, $P/D\cong C_4\times C_2^2$, $M/D\cong C_2^2$, $N/D\cong C_4$, $P'\le D$. Fix $t\in N$ with $N=D\langle t\rangle$. The natural isomorphism $M/D\to MN/N=P/N$ identifies the lines $v$ of $M/D$ with the three overgroups $G_v=N M_v$, where $M_v$ is the preimage of $v$ in $M$. Thus $M_v=M\cap G_v$, $|M:M_v|=2$, and $D\le M_v$.

---

## 1. Intrinsic subspaces of $M/D$

**Lemma 1 (centraliser line).** $C:=C_M(D)$ is normal in $P$, and
$$c(P):=CD/D\ \le\ M/D$$
is a subgroup. It depends only on the pair $(M,N)$ in $P$.

*Proof.* $D=M\cap N$ and $M$ are normal in $P$, so $C=M\cap C_P(D)$ is normal. $CD$ is a subgroup because $D$ is normal. $\square$

**Lemma 2 (squaring map).** Put $W=\mho_1(D)\,M'$. Then $W\trianglelefteq P$, $D/W$ is elementary abelian, and
$$q:M/D\longrightarrow D/W,\qquad mD\longmapsto m^2W$$
is a well-defined $\mathbb F_2$-linear map.

*Proof.* $\mho_1(D)$ is characteristic in $D\trianglelefteq P$, and $M'$ is characteristic in $M\trianglelefteq P$. Hence $W\trianglelefteq P$. We have $M'\le P'\le D$ because $P/D$ is abelian. Thus $W\le D$, and $D'\le M'\le W$. With $\mho_1(D)\le W$ this makes $D/W$ elementary abelian. For $m\in M$ we have $m^2\in D$ since $M/D$ is elementary. For $m,n\in M$,
$$(mn)^2=m^2\,n^m\,n=m^2\,n[n,m]\,n=m^2n^2\,[n,m]^n\equiv m^2n^2\pmod{M'}.$$
Taking $n=d\in D$ gives $(md)^2\equiv m^2d^2\equiv m^2\pmod W$. So $q$ is well defined on $M/D$, and the display shows it is additive. $\square$

**Lemma 3 (commutator map).** Put $R=M'N'[D,P]$, which is normal in $P$. Then
$$\beta:M/D\longrightarrow P'/R,\qquad mD\longmapsto [m,t]R$$
is a well-defined, surjective $\mathbb F_2$-linear map that does not depend on the choice of $t$. In particular $|P':R|\in\{1,2,4\}$.

*Proof.* $M',N',[D,P]$ are normal in $P$, so $R$ is normal. Since $P'\le D$ we have $[P',P]\le[D,P]\le R$, so $P'/R$ is central in $P/R$.

- *Additivity:* $[mm',t]=[m,t]^{m'}[m',t]$, and $[m,t]^{m'}\equiv[m,t]$ modulo $[P',P]\le R$.
- *Well defined on $M/D$:* $[d,t]\in[D,P]\le R$ for $d\in D$.
- *Exponent 2:* $\beta(m)^2\equiv[m^2,t]\in[D,P]$, since $m^2\in D$.
- *Independence of $t$:* any other choice is $t'=t^jd'$ with $j$ odd and $d'\in D$. Then $[m,t']=[m,d'][m,t^j]^{d'}\equiv[m,t]^j\equiv[m,t]$, using centrality modulo $R$ and exponent 2.
- *Surjectivity:* $P'=M'N'[M,N]$ because $P=MN$ with $M,N$ normal. Each $[m,t^kd]\equiv\beta(m)^k$ modulo $R$, and $P'/R$ is central, so $P'/R=\beta(M/D)$. $\square$

**Lemma 4 (equivariance).** Let $\sigma\in\operatorname{Aut}(P)$ with $\sigma(M)=M$ and $\sigma(N)=N$. Let $\bar\sigma$ be the induced automorphism of $M/D\cong P/N$. Then $\bar\sigma$ preserves $c(P)$, $\ker q$ and $\ker\beta$. Moreover $\sigma(G_v)=G_{\bar\sigma(v)}$.

*Proof.* $\sigma$ fixes $D=M\cap N$, so it fixes $C_M(D)$, $\mho_1(D)$, $M'$, $N'$, $[D,P]$, hence also $W$ and $R$.

- $\sigma(m)^2=\sigma(m^2)$, so $q\circ\bar\sigma=\sigma_{D/W}\circ q$.
- $[\sigma(m),\sigma(t)]=\sigma([m,t])$, and $\sigma(t)$ is an admissible generator of $N$ modulo $D$. By Lemma 3, $\beta\circ\bar\sigma=\sigma_{P'/R}\circ\beta$.

Kernels and images of $C$ are therefore preserved. Finally $\sigma(G_v)=\sigma(N)\sigma(M_v)=NM_{\bar\sigma(v)}$. $\square$

**Corollary 5 (symmetry gives at most $2+1$).** Suppose one of $c(P)$, $\ker q$, $\ker\beta$ is a line $v_0$. Then every automorphism of $P$ stabilising both $M$ and $N$ fixes $G_{v_0}$, and permutes the other two $G_v$. In particular:

(a) no such automorphism has order $3$ on $\{G_1,G_2,G_3\}$;

(b) an order-3 automorphism $\tau$ that fixes $N$ and cycles the $G_v$ must move $M$. Moreover, every C4-kernel $M_1$ with $\tau(M_1)=M_1$ and $M_1N=P$ has all three subspaces in $\{0,M_1/D_1\}$.

*Proof.* By Lemma 4, $\bar\sigma$ fixes the line $v_0$. A linear automorphism of $C_2^2$ fixing one line either fixes all three lines or swaps the other two. A $3$-cycle fixes no line, which gives (b). $\square$

**Remark.** Corollary 5(b) is consistent with the YES-track Lemma 8 (a moved C4-kernel lies in a $\tau$-orbit of three kernels). It also says *why* the symmetric bodies of `r4_yes` cannot use a $\tau$-stable kernel with a distinguished line.

Corollary 5 explains the 2+1 split **only for isomorphisms induced by automorphisms of $P$ preserving $(M,N)$**. It does not prove that $G_{v_0}\not\cong G_v$. That would need control of arbitrary abstract isomorphisms, which need not map $N$ to $N$.

## 2. The empirical law

**Conjecture 6 (centraliser-line law).** In Case 2 with $M\cong N$, suppose $c(P)=C_M(D)D/D$ is a line $v_0$. Then $G_{v_0}$ is isomorphic to neither of the other two $G_v$.

If Conjecture 6 holds, a witness must have $c(P)\in\{0,\ M/D\}$.

## 3. Evidence (GAP; scripts and outputs in this directory)

### 3.1 Near-miss amalgams

Files: `line_probe.g` / `.out` / `summarize.ps1` / `line_probe.summary.txt`, `line_probe2.g` / `.out`.

For each candidate, the scripts consider every marked pair $(N,M)$ with $MN=P$ and the full evaluator invariant vector of $M$ equal to that of $N$. They also print, for each line $v$:

- invariants of $G_v$: involution count, $\Omega_1$, $G^{ab}$, $\Phi(G)^{ab}$, $Z(G)$, $G'$, lower central series;
- invariants of $M_v$;
- the predicates "$M_v\supseteq X$" for $X\in\{C_M(M'),C_M(N'),C_M(Z(N)),C_M(D),(M\cap Z_2(P))D\}$;
- several centralising predicates for $G_v$.

The odd line is the $v$ whose $G_v$ data differ from the two (equal) others.

| candidate | $\lvert P\rvert$ | $M'\cong N'$ | class$(M)$ | marked pairs | odd line $=c(P)$ | other selectors |
|---|---|---|---|---|---|---|
| g9_A1 | 1024 | $C_2\times C_4$ | 3 | 64 | 64/64 | none |
| g9_B1 | 2048 | $C_2\times C_8$ | 4 | 64 | 64/64 | none |
| g10_B2 | 4096 | $C_2\times C_4$ | 3 | 16 | 16/16 | none |
| g10_A1 | 2048 | $C_2\times C_8$ | 4 | 128 | 128/128 | none |

In every marked pair, $c(P)$ is a line, the odd overgroup is $G_{c(P)}$, and **the only tested predicate that singles out the odd line is $M_v\supseteq C_M(D)$**. The other predicates are constant across the three lines.

Further details from the first marked pair of each candidate (`line_probe2.out`):

- $\beta=0$ in all four ($P'=R$), so $\ker\beta$ is not a selector there.
- $\ker q=v_0$ in g10_A1 only. In g9_A1 and g9_B1, $q=0$; in g10_B2, $q$ is injective.
- $D$ is nonabelian in all four.

The separating $G$-invariant varies, but it always distinguishes $G_{v_0}$:

- g9_A1: involutions $95$ on $v_0$ versus $47,47$;
- g10_A1: $31$ versus $15,15$;
- g10_B2: involutions are equal ($79$ each), but $\Phi(G_{v_0})^{ab}=C_2^2\times C_4^2$ versus $C_4^3$, and the class distributions differ.

In g9_A1 the extra involutions of $G_{v_0}$ lie in $M_{v_0}\setminus D$ ($24$ of them) and in the coset $t^2M_{v_0}\setminus t^2D$.

The invariant-match criterion is the evaluator's. Exact isomorphism $M\cong N$ was asserted by the candidates' authors and not re-tested here.

### 3.2 Exhaustive small orders

File: `cline_small.g` / `.out`. The script ranges over all $P$ of order $32,64,128$ with $d(P)\ge3$ and a $C_4$ quotient, every $N\ge\Phi(P)$ with $P/N\cong C_2^2$, and every C4-kernel $M$ with $MN=P$ and $\operatorname{IdGroup}(M)=\operatorname{IdGroup}(N)$. It tests the $G_v$ by `IdGroup`. Total: 6,708 configurations. This count differs from the 5,996 in CONTEXT.md; the earlier count presumably used another normalisation, and I did not reconcile the two.

| $\lvert c(P)\rvert$ | configurations | outcome |
|---|---|---|
| line ($\lvert CD/D\rvert=2$) | 1,160 (all of order 128) | $G_{v_0}$ isomorphic to neither other $G_v$ in **all** 1,160: 1,048 with the other two isomorphic, 112 with all three distinct. **0 failures.** |
| all of $M/D$ | 5,548 | 4,948 with a 2+1 split, 600 all distinct |
| $0$ | 0 | — |

So Conjecture 6 holds without exception through order 128. The case $c(P)=0$ never occurs there.

## 4. What is proved, what is missing

**Proved (rigorous, unconditional):** Lemmas 1–4 and Corollary 5. These give a canonical line whenever $c(P)$, $\ker q$ or $\ker\beta$ is one-dimensional. Symmetries of $(P,M,N)$ cannot cycle the $G_v$ in that situation.

**Not proved: Conjecture 6.** Its proof would need an invariant of the abstract group $G_v$ that sees whether the $N$-complementary generator $x_v$ can be taken to centralise $D$. Here is why the natural tools fail.

- *Counting identities only see power statistics.* The identity $\sum_v c(G_v)=c(P)+2c(N)$ holds for statistics defined by the power map. Writing $e_k(v)=\#\{x\in G_v\setminus N:x^{2^k}=1\}$, a witness needs $e_k(v)$ independent of $v$. On the coset $x_{v_0}D$ with $[x_{v_0},D]=1$ one has $(x_{v_0}d)^{2^k}=x_{v_0}^{2^k}d^{2^k}$, an "untwisted" count. On the other lines the count is twisted by the automorphism induced by $x_v$. No general inequality between twisted and untwisted counts holds. For example, with $D=C_4$, inversion gives $4$ involutions in the coset of $D_8$, against $2$ untwisted. So power statistics alone cannot prove Conjecture 6. This matches g10_B2, where all power statistics agree.
- *The separating invariants in g10_B2 are $\Phi(G)^{ab}$ and the class distribution.* These are not additive over $G_v\setminus N$. A proof would need to locate $N$, or at least $D$, inside $G_v$ intrinsically, as was done for class 2 in `r4_no/review_2.md` §B. For class $\ge3$ kernels, I do not have such a description.

**A route to a NO theorem.** Prove Conjecture 6, at least for class$(M)=3$ or $|M'|=8$. Then a witness needs $c(P)\in\{0,M/D\}$.

- The case $c(P)=0$ never occurs through order 128.
- The case $c(P)=M/D$ means $M=D\,C_M(D)$, a central product of $D$ and $C_M(D)$ over $Z(D)$. Then:
  - $[D,M]=D'$, and every element of $M$ induces an inner automorphism of $D$;
  - $[C_M(D),t]\le Z(D)$, so $t$ acts trivially on $C_M(D)/Z(D)\cong C_2^2$;
  - $Z(D)\le Z(M)$.
  
  These structural constraints (proved by the same one-line arguments as Lemma 1) are a natural starting point for a separate attack. They are not pursued here.

**For the YES track.** By Corollary 5(b) and Lemma 4, a witness built from a symmetric body must use a kernel $M$ with $c(P)\in\{0,M/D\}$. Conjecture 6 points the same way: near-miss amalgams with $c(P)$ a line are structurally unable to reach 100. A YES search should therefore filter for $C_M(D)D=M$, or for $C_M(D)\le D$.

**$M'\cong C_4$ sub-case.** Not advanced in this round. Note that no near-miss in §3.1 has cyclic $M'$.
