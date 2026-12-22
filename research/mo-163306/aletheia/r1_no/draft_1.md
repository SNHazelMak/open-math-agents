# mo-163306, track NO, round 1, draft 1

**Claim.** Partial disproof. Case 1 ($N \subseteq M\Phi(P)$, equivalently $MN \neq P$) is **impossible**: there,
$K = M\Phi(P)$ never even has the same element-order statistics as the other two overgroups of $N$. The proof
(Theorem 4) works for any finite group $P$ and only uses equal order statistics of $M$ and $N$. Hence every
witness, if one exists, is in Case 2: $MN = P$, $P/(M\cap N)\cong C_4\times C_2^2$, and $d(P)\ge 3$. In particular,
no 2-generated $P$ works, which rules out Guerboussa's $B(2,4)$-type suggestion. Case 2 remains **open**; Section 4
gives proved necessary conditions, and SG(128,1614) shows that element-order counting alone cannot settle Case 2.

## 0. Setup and notation

$P$ is a finite group (a finite 2-group in the problem), $M,N \trianglelefteq P$, $P/M\cong C_4$, and
$P/N\cong C_2\times C_2$. Write $D = M\cap N$, and let $K$ be the preimage of the subgroup of order $2$ of $P/M$.
For a 2-group, $K = M\Phi(P)$. Let $G_1,G_2,G_3$ be the three subgroups with $N<G_i<P$; these are the preimages of
the three subgroups of order 2 of $P/N$.

For a finite set $X$ of group elements and $d\ge 1$, let $\nu_d(X)=\#\{x\in X: o(x)=d\}$. The **order profile** of
$X$ is $\pi(X) = (\nu_d(X))_{d\ge1}$. If $X\cong Y$ are groups, then $\pi(X)=\pi(Y)$. If $Y\subseteq X$, then
$\pi(X\setminus Y)=\pi(X)-\pi(Y)$ componentwise.

## 1. Elementary lemmas

**Lemma 1 (partition).** $P = G_1\cup G_2\cup G_3$ and $G_i\cap G_j = N$ for $i\ne j$. Hence
$\sum_i \pi(G_i) = \pi(P)+2\pi(N)$, and $\pi(G_i\setminus N)$ are the profiles of the three disjoint pieces of $P\setminus N$.

*Proof.* Every element of the Klein group $P/N$ lies in one of its three subgroups of order 2, and any two of these
subgroups meet trivially. Pull back to $P$. $\square$

**Lemma 2 (Lemma A).** $|P:K|=2$ and $M\le K$. If $x\notin K$, then $xM$ generates $P/M$, $x^2\in K\setminus M$,
$x^4\in M$, and $4\mid o(x)$. In particular every involution of $P$ lies in $K$.

*Proof.* $xM$ lies outside the subgroup of order 2 of the cyclic group $P/M\cong C_4$, so $xM$ has order $4$.
Hence $x^2M$ has order 2 and $x^4M=M$. Since $xM$ has order $4$ and $xM$ is the image of $x$, $4\mid o(x)$. $\square$

**Lemma 3 (dichotomy).** Assume $|M|=|N|$. Then $M\not\le N$, $MN\in\{K,P\}$, and:

* **Case 1** ($MN=K$, equivalently $N\le K$). $K$ is one of the $G_i$, say $K=G_1$. Also $|M:D|=|N:D|=2$ and
  $P/D\cong C_4\times C_2$. For $j=2,3$, the group $G_j/D$ is **cyclic of order 4**, and $N/D$ is its unique
  subgroup of order 2.
* **Case 2** ($MN=P$). $|P:D|=16$, and $\iota:P/D\to P/M\times P/N\cong \mathbb Z/4\times V$ ($V=C_2^2$),
  $xD\mapsto(xM,xN)$, is an isomorphism. $K$ is not among the $G_i$.

*Proof.* If $M\le N$, then $|M|=|N|$ gives $M=N$, but $P/M\not\cong P/N$. So $MN/N$ is a nontrivial subgroup of
$P/N$, and $MN/M$ is a subgroup of the cyclic group $P/M$ with $MN\ne M$ (because $N\not\le M$, by the same
argument). The subgroups of $P/M$ strictly above $M$ are $K/M$ and $P/M$, so $MN\in\{K,P\}$. The map $\iota$ is
always injective, so $P/D$ is abelian.

*Case $MN=K$.* Here $N\le K$ and $|K:N|=|P:N|/2=2$, so $K$ is one of the $G_i$. We have
$|M:D|=|MN:N|=|K:N|=2$ and $|P:D|=|P:M|\,|M:D|=8$. An abelian group of order 8 with quotients $C_4$ and $C_2^2$
is $C_4\times C_2$ ($C_8$ has no $C_2^2$ quotient and $C_2^3$ has no $C_4$ quotient). Write
$P/D=\langle a\rangle\times\langle b\rangle$ with $o(a)=4$ and $o(b)=2$. Its subgroups of order 2 are
$\langle a^2\rangle$, $\langle b\rangle$ and $\langle a^2b\rangle$. The quotient by $\langle a^2\rangle$ is $C_2^2$,
and the quotients by the other two are $\cong C_4$. Hence $N/D=\langle a^2\rangle$ and
$M/D\in\{\langle b\rangle,\langle a^2b\rangle\}$. The index-2 subgroups are $\langle a^2,b\rangle$,
$\langle a\rangle=\{1,a,a^2,a^3\}$ and $\langle ab\rangle=\{1,ab,a^2,a^3b\}$. The last two contain neither $b$ nor
$a^2b$, so $K/D$, which contains $M/D$, equals $\langle a^2,b\rangle$. The other two overgroups of $N/D$ are
$\langle a\rangle$ and $\langle ab\rangle$. Both are cyclic of order 4 with unique subgroup $\langle a^2\rangle=N/D$.

*Case $MN=P$.* Here $|M:D|=|P:N|=4$, so $|P:D|=16=|\mathbb Z/4\times V|$, and the injective map $\iota$ is
bijective. $K\not\supseteq N$, because $KN\supseteq MN=P$ and $K\ne P$. $\square$

GAP check (`struct.g`, `struct.out`). Every $(P,N,M)$ with $|M|=|N|$ and $|P|\in\{16,32,64\}$ was tested: 2,606
configurations in Case 1 and 7,648 in Case 2, with 0 failures. The test covered $P/D\cong C_4\times C_2$ (Case 1),
$P/D\cong C_4\times C_2^2$ (`[16,10]`), $N/D$ cyclic and $M/D$ elementary abelian (Case 2), the cyclicity of
$G_j/D$, and the facts "$x\in G_j\setminus N\Rightarrow x^2\in N\setminus D$" (Case 1) and
"$x\notin K\Rightarrow x^2\in N\setminus D$" (Case 2).

## 2. Case 1 is impossible

**Theorem 4.** Let $P$ be any finite group with $M,N$ as in §0. Assume $\pi(M)=\pi(N)$ (for example $M\cong N$) and
$MN\ne P$. Then $\pi(K)\ne\pi(G)$ for each of the two overgroups $G\in\{G_1,G_2,G_3\}\setminus\{K\}$. In particular
$K\not\cong G$, so $G_1\cong G_2\cong G_3$ fails.

*Proof.* $\pi(M)=\pi(N)$ gives $|M|=|N|$, so Lemma 3 applies, and we are in Case 1 with $K=G_1$. Fix $G\in\{G_2,G_3\}$
and suppose $\pi(K)=\pi(G)$. Subtracting $\pi(N)$ gives
$$\pi(K\setminus N)=\pi(G\setminus N). \tag{1}$$
Subtracting $\pi(D)$ from $\pi(M)=\pi(N)$ gives
$$\pi(M\setminus D)=\pi(N\setminus D). \tag{2}$$
Since $M\le K$ and $M\cap N=D$, we have $M\setminus D\subseteq K\setminus N$, so
$$\nu_d(N\setminus D)\overset{(2)}{=}\nu_d(M\setminus D)\le \nu_d(K\setminus N)\overset{(1)}{=}\nu_d(G\setminus N)\quad\text{for all }d. \tag{3}$$
$G\setminus N\neq\emptyset$. Let $n=\min\{o(x):x\in G\setminus N\}$ and choose $x\in G\setminus N$ with $o(x)=n$. By
Lemma 3, $G/D$ is cyclic of order 4 with unique subgroup of order 2 equal to $N/D$. Since $xD\notin N/D$, $xD$ has
order 4, so $x^2D$ has order 2, so $x^2D\in N/D\setminus\{D\}$, that is, $x^2\in N\setminus D$. Next, $n$ is even:
if $n$ were odd, then $x\in\langle x^2\rangle\le N$, a contradiction. So $o(x^2)=n/2$, and $\nu_{n/2}(N\setminus D)\ge1$.
By (3), $\nu_{n/2}(G\setminus N)\ge 1$, which contradicts the minimality of $n$ because $n/2<n$. $\square$

*Remarks.* (i) The proof never uses $G_3$, nor any information about $L$, the third subgroup between $D$ and $K$.
It shows that $K$ is not isomorphic to $G_2$ and not isomorphic to $G_3$. This explains the data in `CONTEXT.md`:
in all 11,136 Case 1 configurations at orders $\le 128$, the odd overgroup was $K$. (ii) The hypothesis can be
weakened to $\nu_{d}(M\setminus D)=\nu_d(N\setminus D)$ for $d<n$.

GAP check of the stronger, profile-only statement (`prof.g`, `prof.out`). Over all $(P,N,M)$ with $|P|\le 64$ and
$\pi(M)=\pi(N)$, the Case 1 configurations number $2+16+138+1322=1478$, and in none of them does
$\pi(K)=\pi(G)$ for another overgroup $G$. Order 128: partial, no counterexample (see §5).

**Corollary 5.** If $P,M,N$ is a witness (so $G_1\cong G_2\cong G_3$, $M\cong N$), then:
1. $MN=P$, $N\not\le M\Phi(P)$, $|P:M\cap N|=16$, and $P/(M\cap N)\cong C_4\times C_2^2$ via $\iota$ (Lemma 3).
2. $d(P)\ge3$. Indeed, if $d(P)=2$, then $N\supseteq\Phi(P)$ (because $P/N$ is elementary abelian) and
   $|P:N|=4=|P:\Phi(P)|$ give $N=\Phi(P)\le M\Phi(P)=K$, which is Case 1.
3. In particular, no 2-generator 2-group is a witness. This covers the suggestion of Guerboussa (MO 163306
   comments) of 2-generated groups whose automorphisms induce $GL_2(2)$ on $P/\Phi(P)$, such as $B(2,4)$.
   It is consistent with Rickard's negative Magma check of $B(2,4)$.
4. $M/D\cong C_2^2$ and $N/D\cong C_4$.

*Proof.* Combine Lemma 3 with Theorem 4 (the contrapositive). $\square$

## 3. Case 2: coset calculus

From here on, assume Case 2 and identify $P/D$ with $\mathbb Z/4\times V$ via $\iota$. For $(s,v)\in\mathbb Z/4\times V$,
let $C(s,v)$ be the corresponding coset of $D$. Then
$$D=C(0,0),\quad M=\bigcup_v C(0,v),\quad N=\bigcup_s C(s,0),\quad K=\bigcup_{s\text{ even},v}C(s,v),\quad G_i=\bigcup_{s,\ v\in L_i}C(s,v),$$
where $L_1,L_2,L_3$ are the three subgroups of order 2 of $V$, and $\ell_i$ is the nonzero element of $L_i$.

**Lemma 6.** For $x\in C(s,v)$, $x^2\in C(2s,0)$. In particular: (a) for $x\notin K$ ($s$ odd), $x^2\in C(2,0)\subseteq N\setminus D$;
(b) for $x\in K$, $x^2\in D$; (c) $\Phi(P)\le D\cup C(2,0)$, which is the index-2 subgroup of $N$.

*Proof.* $\iota$ is a homomorphism to an abelian group, so $\iota(x^2)=(2s,2v)=(2s,0)$. For (c), $P/\Phi(P)$ is the
largest elementary abelian quotient of $P$, and $(\mathbb Z/4\times V)/\langle(2,0)\rangle$ is elementary abelian, so
$\Phi(P)$ maps into $\langle(2,0)\rangle$. $\square$

## 4. Case 2: proved necessary conditions

Assume Case 2 with $P$ a 2-group, $\pi(M)=\pi(N)$, and $\pi(G_1)=\pi(G_2)=\pi(G_3)$. Every witness satisfies these
hypotheses. Let $2^m=\min\{o(x):x\in P\setminus N\}$.

**Lemma 7.**
(a) Every $x\in M\setminus D$ and every $x\in N\setminus D$ has order $\ge 2^m$. Hence every element of $P$ of order
$<2^m$ lies in $D$. In particular, if $m\ge2$, then all involutions lie in $D$.
(b) Every $x\in P\setminus K$ has order $\ge 2^{m+1}$.
(c) For each $i$, $t:=\nu_{2^m}(G_i\setminus N)>0$ is independent of $i$, and every element of $G_i\setminus N$ of
order $2^m$ lies in $C(0,\ell_i)\cup C(2,\ell_i)\subseteq K$.
(d) Write $\alpha_v=\nu_{2^m}(C(0,v))$ and $\beta_v=\nu_{2^m}(C(2,v))$. Then $\alpha_{\ell_i}+\beta_{\ell_i}=t$ for
$i=1,2,3$, and $\beta_0=\sum_{v\ne0}\alpha_v$. Consequently, $\nu_{2^m}(P\setminus N)=3t=\beta_0+\sum_{v\ne0}\beta_v$.

*Proof.* (a) $M\setminus D=\bigcup_{v\ne0}C(0,v)\subseteq P\setminus N$, so its elements have order $\ge2^m$.
$\pi(M\setminus D)=\pi(N\setminus D)$ follows from $\pi(M)=\pi(N)$. Elements of $P\setminus N$ have order $\ge 2^m$ by
definition, so elements of order $<2^m$ lie in $N$, and then in $D$. (b) By Lemma 6(a), $x^2\in N\setminus D$, so
$o(x)=2o(x^2)\ge 2^{m+1}$. (c) $\pi(G_i\setminus N)=\pi(G_i)-\pi(N)$ is independent of $i$, and the minimum $2^m$ over
$P\setminus N=\bigsqcup_i(G_i\setminus N)$ is attained in some piece, hence in all of them. The location follows
from (b). (d) The first identity is (c) together with (b). For the second, apply (a) and (b) to $\pi(M\setminus D)=\pi(N\setminus D)$
at $d=2^m$: on the $M$ side $\nu_{2^m}(M\setminus D)=\sum_{v\ne0}\alpha_v$, and on the $N$ side only $C(2,0)$
contributes, since $C(1,0)$ and $C(3,0)$ lie outside $K$. $\square$

The Case 1 mechanism (a minimal-order element of $G\setminus N$ squares into $N\setminus D$) fails here exactly
because the minimal elements can sit in $C(0,\ell_i)\cup C(2,\ell_i)$, which squares into $D$. This is the gap.

**Computational status of Case 2** (`prof.out`, `prof128_1165.out`, `one.out`). For orders $\le 64$, the Case 2
configurations with $\pi(M)=\pi(N)$ number $80+1344=1424$. In every one, exactly two of
$\pi(G_1),\pi(G_2),\pi(G_3)$ coincide, and never all three. **At order 128 this fails.**
$P=\mathrm{SmallGroup}(128,1614)$ (with $|P/\Phi(P)|=16$, class 3, and $P^{ab}=C_2^3\times C_4$; likewise $128{,}1615$)
has Case 2 configurations with $\pi(M)=\pi(N)$ **and** $\pi(G_1)=\pi(G_2)=\pi(G_3)$. In one of them,
$M\cong\mathrm{SG}(32,47)$ and $N\cong\mathrm{SG}(32,24)$, so $M\not\cong N$. The overgroups are
$G_i\cong\mathrm{SG}(64,91)$, $\mathrm{SG}(64,195)$, $\mathrm{SG}(64,91)$, with abelianizations $[2,2,4]$, $[2,2,2,4]$, $[2,2,4]$.
**Consequence (counterexample to the profile-only approach):** no argument that uses only element-order counts of
$M,N,G_i$ (and the coset calculus) can exclude Case 2. A Case 2 proof must use finer invariants, for example the
abelianization or $|G_i:\Phi(G_i)|$ (here $d(\mathrm{SG}(64,195))=4\ne3$), or the full isomorphism $M\cong N$.

## 5. Status

**Proved:** Lemmas 1–3 and 6–7, Theorem 4, and Corollary 5. Consequently, the problem is equivalent to Case 2:
find (or exclude) a 2-group $P$ with $d(P)\ge3$, $MN=P$, $P/(M\cap N)\cong C_4\times C_2^2$, $M\cong N$, and
$G_1\cong G_2\cong G_3$.

**Not proved:** impossibility in Case 2.

**What would close the gap:** a statistic $c$ that is invariant under isomorphism and additive over the partition of
Lemma 1, together with an argument like that of Theorem 4 that uses the extra Case 2 structure (the cosets
$C(s,v)$, Lemma 6, and $\pi(M\setminus D)=\pi(N\setminus D)$, where $M\setminus D\subseteq K\setminus N$ is now spread over all three
$G_i$). Natural candidates are counts of $\mathrm{Hom}(\Gamma,-)$ for $\Gamma=C_{2^a}\times C_{2^b}$. These are additive
up to a correction term counting commuting pairs that generate $P$ modulo $N$. Another candidate is an inductive use
of the C4-kernels $M\cap G_i$ of $G_i$ (indeed $G_i/(M\cap G_i)\cong G_iM/M=P/M\cong C_4$ because $N\le G_i$ and $NM=P$).
Further numerical evidence: since profiles alone do not suffice (§4, SG(128,1614)), the next step is to test which
finer invariant (abelianization, $d(G_i)$, $\mathrm{Hom}(C_{2^a}\times C_{2^b},-)$ counts) separates all Case 2
configurations with $M\cong N$, and then try to prove that it does.

Order-128 profile run for Theorem 4 (`prof128_1.out`, `prof128_1165.out`). Both halves hit the 570 s cap before the
final summary. Counterexamples are printed immediately, and no `CASE1COUNTEREX` line appeared. The order-128 check is
therefore **partial** (an unknown prefix of each half). Theorem 4 is proved, so this does not affect its validity.
