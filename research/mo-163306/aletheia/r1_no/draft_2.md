# mo-163306, track NO, round 1, draft 2

**Claim (partial disproof; the full NO answer is NOT proved).**

1. **Case 1 is impossible** ($MN\ne P$, equivalently $N\le M\Phi(P)$). There $K=M\Phi(P)$ does not even have the
   element-order profile of either other overgroup of $N$ (Theorem 4). This holds for every finite group $P$ and only
   needs equal order profiles of $M$ and $N$.
2. Hence every witness lies in **Case 2**: $MN=P$ and $P/(M\cap N)\cong C_4\times C_2^2$. In particular $d(P)\ge3$, so no
   2-generated $P$ works.
3. Case 2 is **not** settled. Inside Case 2 the following are proved impossible:
   - $N$ abelian, equivalently $M\cap N\le Z(P)$ (Corollary 10);
   - $M'N'\le Z(K)$ with $\exp(M'N')\mid 2^{m-1}$, where $2^m$ is the least order of an element outside $N$. This
     includes $|N'|\le2$ with $m\ge2$ (Corollary 11);
   - class $\le2$ together with $d(P)=3$ (Proposition 12).
   A computer-free consequence: no witness has $|P|\le32$, and a witness of order 64 would need $m=1$ (Corollary 13).
4. New general structure (Lemma 9). In Case 2, $K'\le M'N'$ and $P'/M'N'$ is elementary abelian of order $\le4$.
5. Necessary condition (Proposition 14). The action of $P/N$ on $N/N'$ is trivial or faithful.

Results A–D of `review_1.md` appear below as Proposition 8, Corollary 10, Proposition 12 and Proposition 14. Each proof
was checked line by line, and the review's issues 2–7 are fixed (§7 lists the changes).

## 0. Setup and notation

$P$ is a finite group (a finite 2-group in the problem), $M,N\trianglelefteq P$, $P/M\cong C_4$, $P/N\cong C_2\times C_2$.
Put $D=M\cap N$. Let $K$ be the preimage of the subgroup of order 2 of $P/M$. For a 2-group, $K=M\Phi(P)$: every
maximal subgroup contains $\Phi(P)$, so $M\Phi(P)\le K$, and $P/M\Phi(P)$ is an elementary abelian quotient of
$C_4$, hence of order 2. Let $G_1,G_2,G_3$ be the three subgroups with $N<G_i<P$ (the preimages of the three
subgroups of order 2 of $P/N$). Commutators are $[x,y]=x^{-1}y^{-1}xy$, and $X'$ is the derived subgroup.

For a finite set $X$ of group elements, $\nu_d(X)=\#\{x\in X:o(x)=d\}$, and the **order profile** is
$\pi(X)=(\nu_d(X))_{d\ge1}$. Isomorphic groups have equal profiles, and $\pi(X\setminus Y)=\pi(X)-\pi(Y)$ for $Y\subseteq X$.

## 1. Elementary lemmas

**Lemma 1 (partition).** $P=G_1\cup G_2\cup G_3$ and $G_i\cap G_j=N$ for $i\ne j$. Hence
$\sum_i\pi(G_i)=\pi(P)+2\pi(N)$, and the sets $G_i\setminus N$ partition $P\setminus N$.

*Proof.* In the Klein group $P/N$, each nonidentity element lies in exactly one of the three subgroups of order 2,
and these subgroups pairwise meet in the identity. Pull back to $P$. $\square$

(For counts of subgroups or homomorphisms, the analogous identity covers only the subgroups and images that do not
map onto $P/N$. The other terms cannot be dropped silently.)

**Lemma 2 (Lemma A).** $|P:K|=2$ and $M\le K$. If $x\notin K$, then $xM$ generates $P/M$, $x^2\in K\setminus M$,
$x^4\in M$ and $4\mid o(x)$. In particular every involution of $P$ lies in $K$.

*Proof.* $xM$ lies outside the subgroup of order 2 of $P/M\cong C_4$, so it has order 4. The order of $xM$ divides
$o(x)$. $\square$

**Lemma 3 (dichotomy).** Assume $|M|=|N|$. Then $M\not\le N$, $N\not\le M$, $MN\in\{K,P\}$, the map
$\iota:P/D\to P/M\times P/N$, $xD\mapsto(xM,xN)$, is injective, and $P/D$ is abelian.
* **Case 1** ($MN=K$, i.e. $N\le K$). $K$ is one of the $G_i$, say $G_1$. $|M:D|=|N:D|=2$ and
  $P/D\cong C_4\times C_2$. For $j=2,3$, the group $G_j/D$ is cyclic of order 4 with unique subgroup of order 2
  equal to $N/D$.
* **Case 2** ($MN=P$). $|P:D|=16$ and $\iota$ is an isomorphism onto $\mathbb Z/4\times V$ with $V=C_2^2$. $M/D$
  corresponds to $0\times V$, $N/D$ to $\mathbb Z/4\times0$, and $K$ is not among the $G_i$.

*Proof.* If $M\le N$, then $M=N$ since the orders are equal, but $P/M\not\cong P/N$. Symmetrically $N\not\le M$. So
$MN/M$ is a nontrivial subgroup of the cyclic group $P/M$, and therefore $MN\in\{K,P\}$. The kernel of $\iota$ is $D$.
*Case $MN=K$:* $N\le K$ and $|K:N|=2$, so $K$ is some $G_i$. Then $|M:D|=|MN:N|=2$ and $|P:D|=8$. An abelian group
of order 8 with quotients $C_4$ and $C_2^2$ is $C_4\times C_2=\langle a\rangle\times\langle b\rangle$. The quotient by
$\langle a^2\rangle$ is $C_2^2$, and the quotients by $\langle b\rangle$ and $\langle a^2b\rangle$ are $C_4$. Hence
$N/D=\langle a^2\rangle$, and $M/D$ is one of the other two. The index-2 subgroups are $\langle a^2,b\rangle$,
$\langle a\rangle$ and $\langle ab\rangle$, and only the first contains $M/D$. So $K/D=\langle a^2,b\rangle$, and the other two
overgroups of $N/D$ are the cyclic groups $\langle a\rangle$ and $\langle ab\rangle$, each with unique involution $a^2$.
*Case $MN=P$:* $|M:D|=|P:N|=4$, so $|P:D|=16=|\mathbb Z/4\times V|$. If $K\supseteq N$, then $K\supseteq MN=P$, which
is false. $\square$

None of this uses that $P$ is a 2-group. GAP check (`struct.g`/`.out`, all $|P|\in\{16,32,64\}$): 2,606 Case 1 and
7,648 Case 2 configurations with $|M|=|N|$, 0 failures. The review's independent `verify_1.g` reproduces this.

## 2. Case 1 is impossible

**Theorem 4.** Let $P$ be any finite group with $M,N$ as in §0, $\pi(M)=\pi(N)$ (e.g. $M\cong N$) and $MN\ne P$. Then
$\pi(K)\ne\pi(G)$ for both $G\in\{G_1,G_2,G_3\}\setminus\{K\}$. Hence $K\not\cong G$.

*Proof.* $|M|=|N|$, so Lemma 3 puts us in Case 1 with $K=G_1$. Fix $G\in\{G_2,G_3\}$ and suppose $\pi(K)=\pi(G)$.
Subtracting $\pi(N)$ gives (1) $\pi(K\setminus N)=\pi(G\setminus N)$. Subtracting $\pi(D)$ from $\pi(M)=\pi(N)$ gives
(2) $\pi(M\setminus D)=\pi(N\setminus D)$. Since $M\le K$ and $M\cap N=D$, we have $M\setminus D\subseteq K\setminus N$, so
for all $d$,
$$\nu_d(N\setminus D)\overset{(2)}=\nu_d(M\setminus D)\le\nu_d(K\setminus N)\overset{(1)}=\nu_d(G\setminus N).\tag{3}$$
Let $n=\min\{o(x):x\in G\setminus N\}$ and take $x\in G\setminus N$ with $o(x)=n$. By Lemma 3, $xD$ generates the cyclic
group $G/D$ of order 4. So $4\mid n$, and $x^2D$ is the involution of $G/D$, which lies in $N/D$. Thus
$x^2\in N\setminus D$ and $o(x^2)=n/2$. By (3), $G\setminus N$ contains an element of order $n/2<n$. This
contradicts the choice of $n$. $\square$

*Remarks.* (i) The proof never uses the third overgroup. It shows that $K$ is isomorphic to neither of the other two.
(ii) The hypothesis on the kernels can be weakened to $\nu_{n/2}(M\setminus D)\ge\nu_{n/2}(N\setminus D)$, where $n$ is
the least order in $G\setminus N$. The hypothesis $\pi(K)=\pi(G)$, assumed for contradiction, is not weakened.
(iii) *Correction of draft 1.* Draft 1 said the data's "11,136 Case 1 configurations, odd one always $K$" cover all
Case 1 configurations. That count covers only configurations with a matching pair of overgroups. There are also
Case 1 configurations with $M\cong N$ in which all three overgroups are pairwise non-isomorphic, for example
$\mathrm{SG}(128,78)$ with $M\cong N\cong\mathrm{SG}(32,23)$, $K\cong\mathrm{SG}(64,79)$, and other overgroups
$\mathrm{SG}(64,24)$ and $\mathrm{SG}(64,5)$ (`verify_1_targets.out`). Theorem 4 covers these as well.

GAP check (`prof.g`/`.out`, review's `verify_1.out`): all 1,478 Case 1 configurations with $\pi(M)=\pi(N)$ and
$|P|\le64$, plus the order-128/256 samples, have no $G\ne K$ with $\pi(G)=\pi(K)$.

**Corollary 5.** A witness ($M\cong N$, $G_1\cong G_2\cong G_3$) satisfies:
1. $MN=P$, $N\not\le M\Phi(P)$, and $P/(M\cap N)\cong C_4\times C_2^2$, with $M/D\cong C_2^2$ and $N/D\cong C_4$.
2. $d(P)\ge3$. Here $d(P)\ge2$ because $P$ maps onto $C_2^2$. Also $C_4\times C_2^2$ is a quotient of $P$, and its
   largest elementary abelian quotient is $C_2^3$. So $P/\Phi(P)$ maps onto $C_2^3$, giving $d(P)\ge3$.
3. No 2-generator 2-group is a witness. This disposes of the suggestion of Yassine Guerboussa in the comments on
   MO 163306 ([comments](https://mathoverflow.net/posts/163306/comments): Apr 16 2014 19:06 UTC, 2-generator /
   Burnside-group suggestion; Apr 17 2014 10:12 UTC, groups inducing all of $GL_2(2)$ on $P/\Phi(P)$, e.g. $B(2,4)$).
   Jeremy Rickard's comment (Apr 17 2014 12:46 UTC) reports a Magma calculation ruling out $B(2,4)$. That report is
   computational evidence, not a proof. Corollary 5 now gives a proof.

*Proof.* Theorem 4 excludes Case 1, and Lemma 3 describes Case 2. $\square$

## 3. Case 2: coset calculus

From now on assume Case 2, and identify $P/D$ with $\mathbb Z/4\times V$ via $\iota$. Let $C(s,v)$ be the coset of $D$ over
$(s,v)$. Then $D=C(0,0)$, $M=\bigcup_vC(0,v)$, $N=\bigcup_sC(s,0)$, $K=\bigcup_{s\in\{0,2\},v}C(s,v)$ and
$G_i=\bigcup_{s,v\in L_i}C(s,v)$, where $L_i=\{0,\ell_i\}$ runs over the three lines of $V$. Write
$U=M/D\cong C_2^2$ and $W=(K\cap N)/D\cong C_2$. Then $K/D=U\times W$.

**Lemma 6.** For $x\in C(s,v)$ we have $x^2\in C(2s,0)$. Hence (a) $x\notin K\Rightarrow x^2\in C(2,0)\subseteq N\setminus D$;
(b) $x\in K\Rightarrow x^2\in D$; (c) $\Phi(P)D=K\cap N=D\cup C(2,0)$. Note that $K\cap N$ is the unique index-2 subgroup
of $N$ *containing $D$*, not necessarily the unique index-2 subgroup of $N$. (d) If $d(P)=3$, then $\Phi(P)=K\cap N$, and
in particular $D\le\Phi(P)$.

*Proof.* $\iota$ is a homomorphism to an abelian group, so $\iota(x^2)=(2s,2v)=(2s,0)$. (c) The quotient
$(\mathbb Z/4\times V)/\langle(2,0)\rangle$ is elementary abelian, so $\Phi(P)\le K\cap N$. Conversely, if $a\in C(1,0)$, then
$a^2\in\Phi(P)\cap C(2,0)$. (d) $\Phi(P)\le K\cap N$, and both have index 8 (for $K\cap N$: $|P:D|=16$, $|K\cap N:D|=2$). $\square$

## 4. Case 2: consequences of the profile equalities

In this section $P$ is a 2-group in Case 2 with $\pi(M)=\pi(N)$ and $\pi(G_1)=\pi(G_2)=\pi(G_3)$, which every
witness satisfies. Let $2^m=\min\{o(x):x\in P\setminus N\}$ ($m\ge1$).

**Lemma 7.** (a) Elements of $(M\setminus D)\cup(N\setminus D)$ have order $\ge2^m$. Every element of order $<2^m$ lies in $D$.
(b) Elements of $P\setminus K$ have order $\ge2^{m+1}$.
(c) $t:=\nu_{2^m}(G_i\setminus N)>0$ is independent of $i$, and these elements lie in $C(0,\ell_i)\cup C(2,\ell_i)\subseteq K$.
(d) With $\alpha_v=\nu_{2^m}(C(0,v))$ and $\beta_v=\nu_{2^m}(C(2,v))$, we have $\alpha_{\ell_i}+\beta_{\ell_i}=t$ for each $i$
and $\beta_0=\sum_{v\ne0}\alpha_v$.

*Proof.* (a) $M\setminus D\subseteq P\setminus N$, and $\pi(M\setminus D)=\pi(N\setminus D)$. (b) Lemma 6(a) and (a).
(c) $\pi(G_i\setminus N)=\pi(G_i)-\pi(N)$ is independent of $i$. The minimum over the disjoint union
$P\setminus N=\bigsqcup_i(G_i\setminus N)$ is attained in some piece, hence in every piece. The location follows from (b).
(d) The first identity is (c). For the second, compare $\nu_{2^m}$ on $M\setminus D$ and on $N\setminus D$. On the $N$ side, only
$C(2,0)$ contributes, since $C(1,0)$ and $C(3,0)$ lie outside $K$. $\square$

**What profiles alone cannot do (corrected statement of draft 1 §4).** For $P=\mathrm{SG}(128,1614)$ and
$\mathrm{SG}(128,1615)$, there are Case 2 configurations (8 and 32 respectively, review's `verify_1.out`) satisfying
*both aggregate profile equalities* $\pi(M)=\pi(N)$ and $\pi(G_1)=\pi(G_2)=\pi(G_3)$. Example: $M\cong\mathrm{SG}(32,47)$,
$N\cong\mathrm{SG}(32,24)$, and $G_i\cong\mathrm{SG}(64,91),\mathrm{SG}(64,195),\mathrm{SG}(64,91)$. These are not
witnesses, because both isomorphisms fail. So those two equalities, together with the Case 2 quotient structure, are
consistent. This shows that Lemmas 6–7 alone cannot finish Case 2. It does **not** rule out order counts on further
subgroups, or arguments that combine order counts with the actual isomorphisms $M\cong N$ and $G_i\cong G_j$, as in
§5 below.

## 5. Case 2: new obstructions

**Proposition 8 (minimum-order torsion is not a subgroup).** Under the hypotheses of §4, the set
$E=\{x\in P:x^{2^m}=1\}$ is not a subgroup of $P$.

*Proof.* By Lemma 7(b), $E\subseteq K$. Suppose $E$ is a subgroup, and let $H=ED/D\le K/D=U\times W$. By Lemma 7(c), $E$
contains an element over $(0,\ell_i)$ or $(2,\ell_i)$ for each $i$, so the projection $H\to U$ is onto, and
$|H|=4|H\cap W|$. The kernel of the projection $H\to W$ is $H\cap U$, so $|H\cap U|\ge|H|/2=2|H\cap W|$. The subgroups
$E\cap M$ and $E\cap N=E\cap(K\cap N)$ have images $H\cap U$ and $H\cap W$ in $K/D$, both with kernel $E\cap D$. Hence
$|E\cap M|=|E\cap D|\,|H\cap U|$ and $|E\cap N|=|E\cap D|\,|H\cap W|$. But $\pi(M)=\pi(N)$ gives $|E\cap M|=|E\cap N|$,
so $|H\cap U|=|H\cap W|$. Since $|H\cap W|\ge1$, this contradicts $|H\cap U|\ge2|H\cap W|$. $\square$

**Corollary 8'.** Under the hypotheses of §4, $K$ is not abelian. More generally, it is impossible that $K$ has class
$\le2$ and $\exp(K')\mid2^{m-1}$.

*Proof.* In a group of class $\le2$, $(xy)^n=x^ny^n[y,x]^{n(n-1)/2}$. This follows by induction using $yx=xy[y,x]$
with $[y,x]$ central; see e.g. Huppert, *Endliche Gruppen I*, III.1.3. For $n=2^m$, $2^{m-1}$ divides $n(n-1)/2$.
So $x\mapsto x^{2^m}$ is a homomorphism $K\to K$, and its kernel is $E\cap K=E$. Proposition 8 then gives a
contradiction. $\square$

**Lemma 9 (new; general Case 2 structure).** Let $P$ be any finite group in Case 2 (Lemma 3), let $R=M'N'$, choose
$a\in C(1,0)$, and choose $b\in C(0,\ell_1)$, $c\in C(0,\ell_2)$. Then:
(i) $R\trianglelefteq P$ and $R\le D$;
(ii) $[D,P]\le R$;
(iii) $K=M\langle a^2\rangle$ and $K'\le R$;
(iv) $[a,x]^2\in R$ for all $x\in M$, and $P'=R\langle[a,b],[a,c]\rangle$. So $P'/R$ is elementary abelian of order $\le4$.

*Proof.* (i) $M'$ and $N'$ are characteristic in normal subgroups, hence normal in $P$. Also $M',N'\le P'\le D$,
because $P/D$ is abelian. Pass to $\bar P=P/R$. Since $R\le D\le M\cap N$, we get $\bar M\cap\bar N=\bar D$, and $\bar M$, $\bar N$
are abelian. (ii) $\bar D$ is centralized by $\bar M$ and by $\bar N$, and $\bar P=\bar M\bar N$. So $\bar D\le Z(\bar P)$.
(iii) $aM$ generates $P/M\cong C_4$, so $a^2M$ generates $K/M$, and $K=M\langle a^2\rangle$. Let $x\in M$. Then
$[\bar a,\bar x]\in\bar D$, since $P/D$ is abelian, and $\bar x^2\in\bar D$, since $M/D$ is elementary abelian. Both are
central by (ii). Hence $1=[\bar a,\bar x^2]=[\bar a,\bar x][\bar a,\bar x]^{\bar x}=[\bar a,\bar x]^2$. Also
$[\bar a^2,\bar x]=[\bar a,\bar x]^{\bar a}[\bar a,\bar x]=[\bar a,\bar x]^2=1$. So $\bar a^2$ centralizes the abelian group
$\bar M$, and $\bar K=\langle\bar M,\bar a^2\rangle$ is abelian. That is, $K'\le R$. (iv) We showed $[a,x]^2\in R$. Since
$[\bar a,\bar x]$ is central, $[\bar a,\bar x\bar y]=[\bar a,\bar y][\bar a,\bar x]^{\bar y}=[\bar a,\bar x][\bar a,\bar y]$. So
$\bar x\mapsto[\bar a,\bar x]$ is a homomorphism from $\bar M$ into $Z(\bar P)$. It kills $\bar D$ (central) and has image of
exponent $\le 2$. Its image $S$ is therefore generated by $[\bar a,\bar b]$ and $[\bar a,\bar c]$, because $\bar b,\bar c$ generate
$\bar M$ modulo $\bar D$. Now $\bar P=\langle\bar a\rangle\bar D\bar M=\langle\bar a,\bar M\rangle$, $S$ is central (hence normal), and
$\bar a$ commutes with $\bar M$ modulo $S$. So $\bar P/S$ is abelian and $\bar P'=S$. $\square$

GAP check (`n1_small.g`/`.out`): (iii) and (iv) hold in all 7,648 Case 2 configurations with $|M|=|N|$ and
$|P|\le64$ (16 + 400 + 7,232), with 0 failures. At order 128 (`n1_128.g`/`.out`, SmallGroup IDs 1–1092, stopped by
the 480 s CPU cap at ID 1093), they hold in all 38,784 Case 2 configurations with $|M|=|N|$, again with 0 failures.

**Corollary 10 (= review B; no witness with abelian $N$).** In a witness, $N$ is not abelian. Equivalently (given
$M\cong N$), $D\not\le Z(P)$.

*Proof.* By Corollary 5 we are in Case 2. If $N$ is abelian, then so is $M\cong N$, so $R=1$ and $K$ is abelian by
Lemma 9(iii). This contradicts Corollary 8'. For the equivalence: if $N$ is abelian, then $D\le Z(P)$ by Lemma 9(ii).
Conversely, if $D\le Z(P)$, then $N$ is abelian, because $N/D$ is cyclic and $D\le Z(N)$. $\square$

**Corollary 11 (new).** In a witness, it is impossible that $M'N'\le Z(K)$ and $\exp(M'N')\mid2^{m-1}$. In particular, if
$|N'|\le2$, then $m=1$: some involution lies outside $N$.

*Proof.* By Lemma 9(iii), $K'\le M'N'\le Z(K)$, so $K$ has class $\le2$ and $\exp(K')\mid\exp(M'N')\mid2^{m-1}$. This
contradicts Corollary 8'. If $|N'|\le2$, then $|M'|=|N'|\le2$, and normal subgroups of order $\le2$ of a 2-group are
central. So $M'N'\le Z(P)$ and $M'N'$ is generated by at most two central elements of order $\le2$, giving exponent $\le2$.
The first part then excludes $m\ge2$. $\square$

**Proposition 12 (= review C; no witness of class $\le2$ with $d(P)=3$).**

*Proof.* We are in Case 2. Put $A=P'\le Z(P)$, and take $a,b,c$ as in Lemma 9. By Lemma 6(d), $\Phi(P)=K\cap N$. The
images of $a,b,c$ in $P/\Phi(P)\cong P/(K\cap N)\cong\mathbb Z/2\times V$ are $(1,0),(0,\ell_1),(0,\ell_2)$, a basis. So
$P=\langle a,b,c\rangle$ by the Burnside basis theorem. $P/A$ is abelian and generated by the images of $a,b,c$, so every
element is $a^ib^jc^kz$ with $z\in A$. Such an element lies in $D$ iff $4\mid i$ and $2\mid j,k$. Since $A\le D$, this gives
$D=\langle a^4,b^2,c^2,A\rangle$, $N=\langle a,b^2,c^2,A\rangle$, $M=\langle b,c,a^4,A\rangle$, and the three overgroups
$G_l=\langle N,l\rangle$ for $l\in\{b,c,bc\}$. Put $u=[a,b]$, $v=[a,c]$, $w=[b,c]$. In class $\le2$ the commutator map is
bilinear with central values, so $A=\langle u,v,w\rangle$. For generating sets $X$ of the groups above, the derived subgroup
is generated by the commutators of pairs from $X$ (they are central, and killing them makes the group abelian). This gives
$$N'=\langle u^2,v^2,w^4\rangle,\ M'=\langle u^4,v^4,w\rangle,\ G_b'=\langle u,v^2,w^2\rangle,\ G_c'=\langle u^2,v,w^2\rangle,\
G_{bc}'=\langle uv,u^2,v^2,w^2\rangle.$$
(For $G_{bc}$: $[a,bc]=uv$, $[a,b^2]=u^2$, $[a,c^2]=v^2$, $[bc,b^2]=w^{-2}$, $[bc,c^2]=w^2$, $[b^2,c^2]=w^4$.)
If $\exp A\le2$, then $N'=1$, which Corollary 10 excludes. Otherwise let $\exp A=2^e$ with $e\ge2$. Then $N'\le A^2$ has
exponent $\le2^{e-1}$, and so does $M'\cong N'$. Since $w\in M'$, $w^{2^{e-1}}=1$. As $A=\langle u,v,w\rangle$ has
exponent $2^e$, $u^{2^{e-1}}\ne1$ or $v^{2^{e-1}}\ne1$. The subgroups of $2^{e-1}$-th powers of $G_b',G_c',G_{bc}'$ are
$\langle u^{2^{e-1}}\rangle$, $\langle v^{2^{e-1}}\rangle$, $\langle(uv)^{2^{e-1}}\rangle$. Isomorphic overgroups have isomorphic
derived subgroups, so these have equal order, and at least one is nontrivial, so all three are. Then $u^{2^{e-1}}$ and
$v^{2^{e-1}}$ are distinct involutions (their product is nontrivial), and they generate a $C_2^2$. This $C_2^2$ is
$(N')^{2^{e-2}}=\langle u^{2^{e-1}},v^{2^{e-1}},w^{2^e}\rangle$. On the other hand, $(M')^{2^{e-2}}=\langle w^{2^{e-2}}\rangle$
has order $\le2$. This contradicts $M'\cong N'$. $\square$

GAP: the review's `verify_1.g` checked the five derived-subgroup formulas on every applicable class-2, $d(P)=3$
Case 2 configuration in its scan. Its stronger trial claim "derived-subgroup types always differ" **fails** at
$\mathrm{SG}(64,61)$ and $\mathrm{SG}(64,62)$, where $\exp A=2$; Corollary 10 handles that branch.

**Corollary 13 (computer-free small orders).** (a) No witness has $|P|\le32$. (b) A witness of order 64 must have
$m=1$.

*Proof.* Case 1 is excluded by Theorem 4. In Case 2, $|D|=|P|/16$. (a) If $|P|\le32$, then $|D|\le2$, so $D\le Z(P)$,
which Corollary 10 excludes. (b) If $|P|=64$, then $|D|=4$ and $N'\le P'\le D$. If $N'=D$, then $N/N'\cong C_4$ is
cyclic, so $N$ is cyclic (Burnside basis theorem: $N'\le\Phi(N)$), and $N'=1\ne D$, a contradiction. So $|N'|\le2$, and
Corollary 11 gives $m=1$. $\square$

**Proposition 14 (= review D; abelianization identity).** Let $B=N/N'$. For $x_i\in G_i\setminus N$, conjugation induces an
automorphism $\alpha_i$ of $B$ that does not depend on the choice of $x_i$, and $\alpha_i^2=1$. Moreover
$$|G_i:G_i'|=2\,|B:(\alpha_i-1)B|=2\,|\ker(\alpha_i-1)|.$$
Consequently, in a witness the action of $P/N$ on $B$ is trivial or faithful.

*Proof.* $N$ acts trivially on $B$, and $x_i^2\in N$, so the $\alpha_i$ are well defined and $\alpha_i^2=1$. Let $\tilde R$ be the
preimage in $N$ of $(\alpha_i-1)B$. Then $\tilde R\le G_i'$, $\tilde R\supseteq N'$, and $\tilde R$ is $x_i$-invariant, hence
normal in $G_i=\langle N,x_i\rangle$. In $G_i/\tilde R$, $x_i$ centralizes the abelian group $N/\tilde R$, so $G_i/\tilde R$ is abelian
and $G_i'=\tilde R$. For an endomorphism $f$ of a finite abelian group, $|B/f(B)|=|\ker f|$. If $P/N$ acted on $B$ with image
of order 2, then exactly one $\alpha_i$ would be trivial, giving $|G_i:G_i'|=2|B|$ for that $i$ and less for the others. $\square$

This identity fixes the order of $G_i^{ab}$ but not its isomorphism type. GAP (`n1_small.out`): the formula holds in all
648 Case 2 configurations with $M\cong N$ and $|P|\le64$. The action is trivial in 352 of them, faithful in 32, and of
order 2 in 264 (these are excluded by the proposition). The formula also holds in all 3,708 Case 2 configurations with
$M\cong N$ at order 128, IDs 1–1092 (trivial 1,744, faithful 480, order 2 1,484).

**Data remark.** Every Case 2 configuration with $M\cong N$ at $|P|\le64$ (648 configurations), and at order 128 with
IDs $\le1092$ (3,708 configurations), has $|N'|\le2$ and $m=2$ (`n1_small.out`, `n1_128.out`). Corollary 11
therefore shows, without using the computed isomorphism types of the $G_i$, that none of them can be completed to a
witness. Even the profile hypotheses on the $G_i$ are enough. This does **not** cover the rest of order 128 or larger
orders. Abelianization alone does not separate them: in $\mathrm{SG}(128,696)$ there is a Case 2
configuration with $M\cong N\cong\mathrm{SG}(32,22)$ and overgroups $\mathrm{SG}(64,90),\mathrm{SG}(64,61),\mathrm{SG}(64,90)$,
all with abelianization $C_2^2\times C_4$ (review). This also corrects the blanket Case 2 abelianization claim in
`CONTEXT.md`.

## 6. Status

**Proved (no computer):** Lemmas 1–3, 6, 7, 9; Theorem 4; Corollaries 5, 8', 10, 11, 13; Propositions 8, 12, 14.
A witness must therefore satisfy all of the following: Case 2; $d(P)\ge3$; $|P|\ge64$; $N$ non-abelian; $E$ (the set
of elements of order $\le 2^m$) not a subgroup; not ($M'N'\le Z(K)$ and $\exp(M'N')\mid2^{m-1}$); not (class $\le2$ and
$d(P)=3$); action of $P/N$ on $N/N'$ trivial or faithful.

**Not proved:** impossibility in Case 2 in general. Specific open subcases: $m=1$ with $|N'|\le2$ (including order 64,
which the exhaustive search excludes, but no hand proof is given); class 2 with $d(P)\ge4$; class $\ge3$.

**Computational facts used only as evidence:** exhaustive search to $|P|\le256$ found no witness (`CONTEXT.md` and the
review's check of `search/out/triple_8_w0.txt`).

**What would close the gap.** (1) A version of Proposition 8 for $m=1$. One idea is to replace $E$ by
$E_2=\{x\in K:x^4=1\}$, which is a subgroup when $K'$ is central of exponent 2. The counting then gives a contradiction
unless $C(2,0)$ contains an element of order $\le4$. In that remaining case $\nu_{\le4}(C(1,0)\cup C(3,0))=2|E_2\cap D|$
would be forced. This is a sketch only, not checked in detail. (2) A replacement for Corollary 8' when $K'$ is not
central. Lemma 9 bounds $K'$ by $R=M'N'$, so an induction on $|R|$ via $P/R$ is natural, but $M\cong N$ does not
descend to $P/R$ ($R$ is not characteristic in $M$). (3) Extending Proposition 12 to $d(P)\ge4$, where extra generators
from $D$ enter $N',M',G_i'$.

## 7. Changes from draft 1 (review issues)

- Issue 1 (scope): the claim block and §6 state plainly that Case 2 is open. Research directions are labelled as sketches.
- Issue 2: the false "all 11,136 Case 1 configurations" claim is retracted and corrected in Remark 4(iii), with the
  $\mathrm{SG}(128,78)$ example.
- Issue 3: §4 now states precisely what SG(128,1614/1615) refutes, and that these are not witnesses.
- Issue 4: Corollary 5(2) excludes $d(P)<2$ and derives $d(P)\ge3$ from the $C_4\times C_2^2$ quotient. Comment
  attributions are dated and linked, and Rickard's report is labelled as a computation.
- Issue 5: the abelianization limitation (SG(128,696)) is recorded in the data remark of §5.
- Issue 6: Remark 4(ii) specifies which hypothesis is weakened.
- Issue 7: Lemma 6(c) now says "unique index-2 subgroup of $N$ containing $D$".
- Added: Results A–D (Propositions 8, 12, 14 and Corollaries 8', 10) with full proofs, plus the new Lemma 9,
  Corollary 11 and Corollary 13, and the GAP checks `n1_small.g`/`n1_128.g`.
