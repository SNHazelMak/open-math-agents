# O6 — Maximal-class steps cannot repeat

## Claim

Let \(p\) be a prime. A finite \(p\)-group is said to have **maximal class** when it has order \(p^n\) with \(n\ge 3\) and nilpotency class \(n-1\).

**Theorem.** Let \(P\) be a \(p\)-group of maximal class. Then \(\operatorname{Aut}(P)\) is a \(p\)-group of maximal class if and only if \(P\cong D_8\). In that case \(\operatorname{Aut}(P)\cong D_8\).

**Corollary.** In a cycle of nilpotent groups, two consecutive Sylow \(p\)-subgroups are both of maximal class only if both are isomorphic to \(D_8\). In particular, the only periodic sequence of maximal-class \(p\)-groups under the operator \(\operatorname{Aut}\) is the constant sequence \(D_8\).

This is not a restatement of O2. O2 forbids a nilpotent cycle in which *every* Sylow has class at most \(2\) or centre of prime order. It allows a prime-centre group of class at least \(3\) to be followed by another prime-centre group, so long as some other level has class at least \(3\) and centre of order at least \(p^2\). The theorem forbids the single step in which both a group and its automorphism group have maximal class, except for the fixed point \(D_8\).

## Proof

Throughout, \(p\) is a prime and groups are finite. Write \(\gamma_1(G)=G\) and \(\gamma_{i+1}(G)=[\gamma_i(G),G]\). The class of \(G\) is the largest \(c\) with \(\gamma_{c+1}(G)=1\) and \(\gamma_c(G)\ne 1\), or \(0\) if \(G=1\). Conjugation is written \(g^x=x^{-1}gx\), and \(c_x\) is the inner automorphism \(g\mapsto g^x\).

Two elementary facts are used repeatedly. If \(G/Z(G)\) is cyclic, then \(G\) is abelian: \(G=\langle Z(G),x\rangle\), and any two elements \(zx^a\), \(z'x^b\) commute. If \(G\) is a \(p\)-group and \(G/G'\) is cyclic, then \(G\) is cyclic: \(G/\Phi(G)\) is a quotient of the cyclic group \(G/G'G^p\cong (G/G')/(G/G')^p\), so \(d(G)\le 1\). Consequently a nonabelian \(p\)-group has \(|G/G'|\ge p^2\). Also, a group of order \(p^m\) has class at most \(m\): the lower central series has one strict descent per unit of class, and each descent has index at least \(p\).

### 1. Structure of a group of maximal class

**Lemma 1.** Let \(G\) have order \(p^n\), \(n\ge 3\), and class \(n-1\). Then \(|Z(G)|=p\), \(Z(G)=\gamma_{n-1}(G)\), \(G/Z(G)\) has class \(n-2\), \(|G/G'|=p^2\) and \(|\gamma_i(G)/\gamma_{i+1}(G)|=p\) for every \(i\ge 2\). In particular \(G/Z(G)\) has maximal class whenever \(n\ge 4\), and \(|Z_2(G)/Z(G)|=p\).

*Proof.* Induction on \(n\).

If \(n=3\) and \(|Z(G)|\ge p^2\), then \(G/Z(G)\) is cyclic, so \(G\) is abelian, contradicting class \(2\). Thus \(|Z(G)|=p\). Class \(2\) means \(1\ne\gamma_2(G)\le Z(G)\), so \(\gamma_2(G)=Z(G)\) and \(|G/G'|=p^2\). The quotient \(G/Z(G)\) has order \(p^2\) and class \(1\). There is no factor \(\gamma_i/\gamma_{i+1}\) with \(i\ge 2\) other than \(\gamma_2/\gamma_3\), of order \(p\).

Now take \(n\ge 4\), and assume the lemma for maximal-class groups of order \(p^{n-1}\). The term \(\gamma_{n-1}(G)\) is nontrivial and central. Let \(N\le\gamma_{n-1}(G)\) have order \(p\); then \(N\) is central, hence normal. The quotient \(G/N\) has order \(p^{n-1}\). If \(\gamma_{n-1}(G)\not\le N\), then \(\gamma_{n-1}(G/N)\ne 1=\gamma_n(G/N)\), so \(G/N\) has class at least \(n-1\). The lower central series of a group of order \(p^{n-1}\) cannot stabilise before its last nontrivial term, so class \(n-1\) means \(n-1\) strict descents. Their indices multiply to \(p^{n-1}\) and each is at least \(p\), so each equals \(p\). In particular the abelianisation has order \(p\). A \(p\)-group with cyclic abelianisation is cyclic, hence of class \(1\), which cannot equal \(n-1\ge 3\). Thus \(\gamma_{n-1}(G)=N\) has order \(p\).

The same term is not killed one step earlier: \(\gamma_{n-2}(G)\not\le N\), because otherwise \(\gamma_{n-1}(G)=[\gamma_{n-2}(G),G]\le[N,G]=1\). Therefore \(G/N\) has class exactly \(n-2\) and has maximal class. The inductive hypothesis gives \(|Z(G/N)|=p\) and \(Z(G/N)=\gamma_{n-2}(G)/N\). Since \(Z(G)/N\le Z(G/N)\), one has \(|Z(G)|\le p^2\). If equality holds, then \(Z(G)/N=Z(G/N)\), so \(Z(G)=\gamma_{n-2}(G)\) and
\[
[G,Z(G)]=[G,\gamma_{n-2}(G)]=\gamma_{n-1}(G)=N\ne 1,
\]
contradicting centrality of \(Z(G)\). Hence \(|Z(G)|=p\). Combined with \(N\le Z(G)\) this yields \(Z(G)=\gamma_{n-1}(G)\).

In particular \(\gamma_{n-2}(G)\not\le Z(G)\): otherwise \(\gamma_{n-1}(G)=[\gamma_{n-2}(G),G]=1\). Thus \(G/Z(G)\) has class \(n-2\). For \(n\ge 4\) it therefore has maximal class, and the inductive hypothesis supplies \(|Z(G/Z(G))|=p\), that is \(|Z_2(G)/Z(G)|=p\).

By induction,
\[
|(G/Z(G))/(G/Z(G))'|=p^2.
\]
Here \((G/Z(G))'=G'Z(G)/Z(G)=G'/Z(G)\), because \(Z(G)=\gamma_{n-1}(G)\le G'\). Thus \(|G/G'|=p^2\). For \(2\le i\le n-2\) the factor \(\gamma_i(G)/\gamma_{i+1}(G)\) is isomorphic to the corresponding factor of \(G/Z(G)\), of order \(p\) by induction, and \(\gamma_{n-1}(G)/\gamma_n(G)\) has order \(p\). ∎

**Lemma 2.** Under the hypotheses of Lemma 1, \(G/G'\) is elementary abelian, \(\Phi(G)=G'\) and \(|\gamma_i(G)|=p^{n-i}\) for \(2\le i\le n\).

*Proof.* The order formula is Lemma 1. Since \(G\) is nonabelian, \(d(G)\ge 2\), so \(|G/\Phi(G)|\ge p^2\). But \(\Phi(G)=G'G^p\) contains \(G'\), and \(|G/G'|=p^2\), so \(\Phi(G)=G'\), \(d(G)=2\) and \(G^p\le G'\). Thus \(G/G'\) has exponent \(p\). ∎

**Lemma 3.** Under the hypotheses of Lemma 1, for each \(k\le n-2\) there is a unique normal subgroup of \(G\) of order \(p^k\), namely \(\gamma_{n-k}(G)\).

*Proof.* By Lemma 2, \(\gamma_{n-k}(G)\) is normal of order \(p^k\) for \(1\le k\le n-2\) (here \(n-k\ge 2\)). Uniqueness is by induction on \(n\). For \(n=3\) the only constraint is \(k\le 1\): every nontrivial normal subgroup meets \(Z(G)\), which has order \(p\), so \(Z(G)\) is the unique normal subgroup of order \(p\). For \(n\ge 4\), let \(N\trianglelefteq G\) with \(|N|=p^k\) and \(k\le n-2\). Then \(N\cap Z(G)\ne 1\), so \(Z(G)\le N\). If \(k=1\), then \(N=Z(G)=\gamma_{n-1}(G)\). If \(k\ge 2\), the image \(N/Z(G)\) is normal of order \(p^{k-1}\) in the maximal-class group \(G/Z(G)\) of order \(p^{n-1}\), and \(1\le k-1\le (n-1)-2\). By induction that image is \(\gamma_{n-k}(G)/Z(G)\), so \(N=\gamma_{n-k}(G)\). ∎

### 2. The central automorphisms trivial on the abelianisation

Let \(G\) be as in Lemma 1, and write \(Z=Z(G)\) and \(V=G/G'\cong C_p\times C_p\). For each homomorphism \(f:G\to Z\) define \(\alpha_f:G\to G\) by \(\alpha_f(g)=gf(g)\).

**Lemma 4.** Each \(\alpha_f\) is an automorphism of \(G\), the map \(f\mapsto\alpha_f\) is an injective homomorphism from \(\operatorname{Hom}(G,Z)\) into \(\operatorname{Aut}(G)\), and its image \(C\) is elementary abelian of order \(p^2\). Every element of \(C\) acts trivially on \(V\). If \(x\in Z_2(G)\), then \(c_x\in C\), and
\[
C\cap\operatorname{Inn}(G)=\{c_x:x\in Z_2(G)\}\cong Z_2(G)/Z.
\]
In particular, if \(n\ge 4\) then \(|C\cap\operatorname{Inn}(G)|=p\).

*Proof.* Since the values of \(f\) are central, \(\alpha_f(gh)=ghf(g)f(h)=\alpha_f(g)\alpha_f(h)\). If \(\alpha_f(g)=1\), then \(g=f(g)^{-1}\in Z\le G'\) by Lemma 1, so \(f(g)=1\) (any homomorphism into an abelian group vanishes on \(G'\)) and \(g=1\). Thus \(\alpha_f\) is an automorphism. Also \(\alpha_f(\alpha_{f'}(g))=\alpha_f(gf'(g))=gf'(g)f(g)\), since \(f\) vanishes on \(Z\le G'\) and \(f'(g)\) is central, so \(\alpha_f\alpha_{f'}=\alpha_{ff'}\). The kernel of \(f\mapsto\alpha_f\) is trivial, and \(\operatorname{Hom}(G,Z)=\operatorname{Hom}(V,Z)\cong\operatorname{Hom}(C_p^2,C_p)\) has order \(p^2\). Triviality on \(V\) is the condition \(f(G)\le G'\), which holds because \(f(G)\le Z\le G'\).

Conversely, if \(c_x=\alpha_f\), then \([g,x]=f(g)\in Z\) for every \(g\), so \(x\in Z_2(G)\). In the other direction take \(x\in Z_2(G)\). The commutator map \(\varphi_x:g\mapsto[g,x]\) is a homomorphism \(G\to Z\): the class-two identity in the subgroup generated by \(x\) and \(g\) is not needed, because
\[
[gh,x]=[g,x]^h[h,x]=[g,x][h,x]
\]
once \([g,x]\) is central. Its kernel has index \(1\) or \(p\). In the latter case the kernel is maximal, hence contains \(\Phi(G)=G'\). In the former case the map is trivial. Either way \(\varphi_x\) vanishes on \(G'\) and \(c_x=\alpha_{\varphi_x}\in C\). The kernel of \(x\mapsto c_x\) on \(Z_2(G)\) is \(Z\), so the displayed intersection formula follows. For \(n\ge 4\), Lemma 1 gives \(|Z_2(G)/Z|=|Z(G/Z)|=p\). ∎

**Lemma 5.** The subgroup \(C\) is normal in \(\operatorname{Aut}(G)\). If \(\beta\in\operatorname{Aut}(G)\) fixes \(Z\) pointwise, then for every \(f\in\operatorname{Hom}(G,Z)\)
\[
\beta^{-1}\alpha_f\beta=\alpha_{f\circ\beta}.
\]
In particular, if a \(p\)-subgroup \(A\le\operatorname{Aut}(G)\) acts trivially on \(V\), then \(C\le Z(A)\).

*Proof.* \(Z\) is characteristic. For \(\beta\in\operatorname{Aut}(G)\) and \(g\in G\),
\[
(\beta^{-1}\alpha_f\beta)(g)
=\beta^{-1}\bigl(\beta(g)\,f(\beta(g))\bigr)
=g\cdot\beta^{-1}\bigl(f(\beta(g))\bigr).
\]
The assignment \(g\mapsto\beta^{-1}(f(\beta(g)))\) is a homomorphism \(G\to Z\), so the conjugate lies in \(C\). Thus \(C\trianglelefteq\operatorname{Aut}(G)\). If in addition \(\beta\) fixes \(Z\) pointwise, the displayed element is \(f(\beta(g))\), and the conjugate is \(\alpha_{f\circ\beta}\).

Now let \(A\) be a \(p\)-subgroup of \(\operatorname{Aut}(G)\). The restriction \(A\to\operatorname{Aut}(Z)\cong C_{p-1}\) is a homomorphism from a \(p\)-group to a group of order \(p-1\), hence trivial, including when \(p=2\). So every element of \(A\) fixes \(Z\) pointwise. If it also acts as the identity on \(V\), then \(f\circ\beta=f\) and that element commutes with every element of \(C\). ∎

### 3. No Sylow subgroup of the automorphism group has maximal class for \(|G|\ge p^4\)

**Proposition 6.** Let \(G\) have maximal class and order \(p^n\) with \(n\ge 4\). No Sylow \(p\)-subgroup of \(\operatorname{Aut}(G)\) has maximal class. In particular \(\operatorname{Aut}(G)\) itself is not a \(p\)-group of maximal class.

*Proof.* Write \(I=\operatorname{Inn}(G)\cong G/Z\), so \(|I|=p^{n-1}\ge p^3\), and let \(C\) be the subgroup of Lemma 4. Thus \(|C|=p^2\) and \(|C\cap I|=p\). Both \(C\) and \(I\) are \(p\)-groups. Lemma 5 gives \(C\trianglelefteq\operatorname{Aut}(G)\), and \(I\) is normal in \(\operatorname{Aut}(G)\). A normal \(p\)-subgroup of a finite group is contained in every Sylow \(p\)-subgroup, so if \(A\) is any Sylow \(p\)-subgroup of \(\operatorname{Aut}(G)\) then \(C\le A\) and \(I\le A\). A normal subgroup of \(\operatorname{Aut}(G)\) which is contained in \(A\) is normal in \(A\), so \(C\trianglelefteq A\) and \(I\trianglelefteq A\). Therefore \(CI\) is a subgroup of \(A\) and
\[
|CI|=|C|\,|I|/|C\cap I|=p^n.
\]

Assume for contradiction that \(A\) has maximal class, of order \(p^m\). Lemmas 1--3 apply to \(A\). Let \(\rho:A\to\operatorname{Aut}(V)\cong\operatorname{GL}(2,p)\) be the action on the abelianisation. The order of \(\operatorname{GL}(2,p)\) is \((p^2-1)(p^2-p)=p(p-1)^2(p+1)\), so a \(p\)-subgroup has order \(1\) or \(p\). Inner automorphisms act trivially on \(V\), because \(g^x=g[g,x]\) and \([g,x]\in G'\). Lemma 4 says that \(C\) does too. Hence \(CI\) lies in \(K=\ker\rho\).

If \(\rho(A)=1\), then Lemma 5 gives \(C\le Z(A)\). A maximal-class group has centre of order \(p\), while \(|C|=p^2\). This is absurd. Thus \(|\rho(A)|=p\), \(K\) has index \(p\), and
\[
|A|=p\,|K|\ge p\,|CI|=p^{n+1}.
\]
In particular \(m\ge n+1\ge 5\), so \(p^{n-1}=|I|\le p^{m-2}\). Both \(I\) and \(C\) are nontrivial and normal in \(A\). Lemma 3 supplies a unique normal subgroup of each order at most \(p^{m-2}\), namely a lower-central term: the unique normal subgroup of order \(p^{n-1}\) is \(\gamma_j(A)\) where \(j=m-(n-1)=m-n+1\ge 2\), and the unique normal subgroup of order \(p^2\) is \(\gamma_{m-2}(A)\). Therefore \(I=\gamma_j(A)\) and \(C=\gamma_{m-2}(A)\).

The lower central series is strictly descending until it reaches \(1\), and
\[
m-2-(m-n+1)=n-3\ge 1,
\]
so \(m-2>j\) and \(\gamma_{m-2}(A)\le\gamma_{j+1}(A)<\gamma_j(A)\). Hence \(C\le I\), contradicting \(|C\cap I|=p<p^2\). ∎

### 4. Order \(p^3\), and the identification of \(D_8\)

**Lemma 7.** Let \(G\) be nonabelian of order \(p^3\). If \(p\) is odd, then \(p-1\) divides \(|\operatorname{Aut}(G)|\) and \(\operatorname{Aut}(G)\) is not nilpotent. If \(p=2\), then \(G\cong D_8\) and \(\operatorname{Aut}(G)\cong D_8\), or \(G\cong Q_8\), \(|\operatorname{Aut}(G)|=24\) and \(\operatorname{Aut}(G)\) is not nilpotent.

*Proof.* For \(p\) odd there are two isomorphism types. In a group of class \(2\), the commutator is bilinear and central, and the collection formula \((xy)^k=x^ky^k[y,x]^{k(k-1)/2}\) holds by induction on \(k\): the inductive step moves \(x\) through \(y^k\) at the cost of \([y,x]^k\), and \(k+k(k-1)/2=(k+1)k/2\).

- Exponent \(p\): \(G=\langle x,y\rangle\) with \(x^p=y^p=[x,y]^p=1\) and \(z=[x,y]\) central. For \(\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\operatorname{GL}(2,p)\),
  \[
  [x^ay^c,x^by^d]=[x,y]^{ad-bc},
  \]
  because \([x^a,y^d]=z^{ad}\), \([y^c,x^b]=z^{-cb}\) and the other pairs commute. The assignments \(x\mapsto x^ay^c\), \(y\mapsto x^by^d\) and \(z\mapsto z^{ad-bc}\) therefore preserve the relations. The induced endomorphism is injective: the induced map on \(G/\langle z\rangle\) is invertible, so the kernel is contained in \(\langle z\rangle\), and multiplication by the determinant is injective on \(\langle z\rangle\). Distinct matrices induce distinct maps on \(G/\langle z\rangle\). This embeds \(\operatorname{GL}(2,p)\) into \(\operatorname{Aut}(G)\), so \(p^2-1\) divides \(|\operatorname{Aut}(G)|\).

  The same embedding shows that \(\operatorname{Aut}(G)\) is not nilpotent. In a nilpotent group, elements of coprime order commute. The images of \(u=\begin{pmatrix}1&1\\0&1\end{pmatrix}\) and \(d=\begin{pmatrix}2&0\\0&1\end{pmatrix}\) do not: \(d^{-1}ud=\begin{pmatrix}1&2^{-1}\\0&1\end{pmatrix}\ne u\), while \(u\) has order \(p\) and \(d\) has order dividing \(p-1\).

- Exponent \(p^2\): \(G=\langle x,y\mid x^{p^2}=y^p=1,\ y^{-1}xy=x^{1+p}\rangle\), so \([x,y]=x^p\) and \([y,x]=x^{-p}\). For each \(k\) coprime to \(p\), the assignments \(x\mapsto x^k\) and \(y\mapsto y\) preserve the relations, because
  \[
  y^{-1}x^ky=(y^{-1}xy)^k=x^{k(1+p)}=(x^k)^{1+p}.
  \]
  Distinct units give distinct automorphisms, so these maps form a subgroup \(H\) of order \(\varphi(p^2)=p(p-1)\). Thus \(p-1\) divides \(|\operatorname{Aut}(G)|\).

  The assignments \(x\mapsto xy\) and \(y\mapsto y\) also preserve the relations. The collection formula gives \((xy)^p=x^py^p[y,x]^{p(p-1)/2}=x^p\), since \(y^p=1\) and the exponent \(p(p-1)/2\) is divisible by \(p\) while \(x^{-p}\) has order \(p\). Thus \((xy)^{p^2}=(x^p)^p=1\). Also \(y^{-1}(xy)y=(y^{-1}xy)y=x^{1+p}y\), while
  \[
    (xy)^{1+p}=(xy)(xy)^p=(xy)x^p=x^{1+p}y,
  \]
    the last step because \([y,x^p]=[y,x]^p=1\). Call this automorphism \(\tau\). Then \(\tau^j(x)=xy^j\), so \(\tau\) has order \(p\).

  Suppose \(\operatorname{Aut}(G)\) were nilpotent. Then \(H\) would be nilpotent, hence the direct product of its Sylow subgroups. The elements \(x\mapsto x^{1+pm}\) form a subgroup of order \(p\), and \((1+pm)^p\equiv 1\pmod{p^2}\), so this is the Sylow \(p\)-subgroup of \(H\). The complementary Hall subgroup therefore has order \(p-1\) and contains a nontrivial element \(\delta\), necessarily of the form \(x\mapsto x^k\), \(y\mapsto y\), with \(k\not\equiv 1\pmod p\). Nilpotency would force \(\delta\) to commute with \(\tau\). But
  \[
  \delta\tau(x)=x^ky,\qquad \tau\delta(x)=(xy)^k=x^ky^kx^{-pk(k-1)/2},
  \]
  and these are equal only if \(y^{k-1}\in\langle x^p\rangle\). That intersection is trivial and \(y\) has order \(p\), so \(p\) divides \(k-1\), a contradiction. Thus \(\operatorname{Aut}(G)\) is not nilpotent.

For \(p=2\) the two groups are \(D_8\) and \(Q_8\).

In \(D_8=\langle r,s\mid r^4=s^2=1,\ srs=r^{-1}\rangle\) one has \(sr=r^{-1}s\), so \(r^ks=sr^{-k}\) and \(sr^ms=r^{-m}\). The eight assignments \(r\mapsto r^e\), \(s\mapsto sr^k\) with \(e=\pm 1\) and \(k\in\{0,1,2,3\}\) preserve the relations:
\[
(sr^k)^2=sr^ksr^k=r^{-k}r^k=1,
\]
\[
(sr^k)r^e(sr^k)=sr^{k+e}sr^k=r^{-(k+e)}r^k=r^{-e}.
\]
Each is surjective, because \(r^e\) generates \(\langle r\rangle\) and \(sr^k\) lies outside \(\langle r\rangle\). Thus \(|\operatorname{Aut}(D_8)|=8\). These automorphisms do not all commute: if \(\alpha(r)=r\), \(\alpha(s)=sr\) and \(\beta(r)=r^{-1}\), \(\beta(s)=s\), then \(\alpha\beta(s)=sr\) while \(\beta\alpha(s)=sr^{-1}\). So \(\operatorname{Aut}(D_8)\) is nonabelian. Its inner automorphism group is \(D_8/Z(D_8)\cong C_2\times C_2\). By the classification of groups of order \(8\), the only nonabelian groups are \(D_8\) and \(Q_8\), and \(Q_8\) has a unique element of order \(2\), so it has no subgroup \(C_2\times C_2\). Hence \(\operatorname{Aut}(D_8)\cong D_8\).

In \(Q_8=\{\pm 1,\pm i,\pm j,\pm k\}\) there are six elements of order \(4\), and \(i^2=j^2=-1\) is the unique element of order \(2\). An automorphism may send \(i\) to any of the six and \(j\) to any of the four elements of order \(4\) outside \(\langle i\rangle\). Each such assignment preserves the relations: the quotient of \(Q_8\) by any cyclic subgroup of order \(4\) has order \(2\) and acts on that subgroup by its unique nontrivial automorphism, inversion, and the images have the same square. Extending by \(k\mapsto ij\) gives \(24\) automorphisms, so \(|\operatorname{Aut}(Q_8)|=24\).

The three subgroups \(\langle i\rangle\), \(\langle j\rangle\) and \(\langle k\rangle\) are permuted by \(\operatorname{Aut}(Q_8)\). The kernel of the resulting homomorphism to \(S_3\) consists of the automorphisms preserving each of them, hence sending \(i\mapsto\pm i\) and \(j\mapsto\pm j\). All four sign combinations preserve the relations, as already used to count the automorphisms, so the kernel has order \(4\). Inner automorphisms lie in the kernel and \(\operatorname{Inn}(Q_8)\cong Q_8/Z(Q_8)\) has order \(4\), so the kernel is exactly the inner automorphism group. The image therefore has order \(24/4=6\), so it is all of \(S_3\). A group with \(S_3\) as a quotient is not nilpotent. ∎

### 5. Conclusion

If \(P\) has maximal class and order at least \(p^4\), Proposition 6 says that no Sylow \(p\)-subgroup of \(\operatorname{Aut}(P)\) has maximal class, so \(\operatorname{Aut}(P)\) itself is not a \(p\)-group of maximal class. If \(|P|=p^3\), Lemma 7 says the same unless \(P\cong D_8\), in which case \(\operatorname{Aut}(P)\cong D_8\). This is the theorem.

A finite nilpotent group is the direct product of its Sylow subgroups, and each Sylow subgroup is characteristic. If \(G=P\times Q\) with \(\gcd(|P|,|Q|)=1\), every automorphism preserves the factors, and every pair of automorphisms of the factors extends, so \(\operatorname{Aut}(G)\cong\operatorname{Aut}(P)\times\operatorname{Aut}(Q)\). The same holds for any finite number of Sylow subgroups.

Now let \(G\) be nilpotent, let \(P\) be a Sylow \(p\)-subgroup of maximal class, and suppose that a Sylow \(p\)-subgroup \(S\) of \(\operatorname{Aut}(G)\) also has maximal class. Write \(G=P\times Q\) as above. Then \(\operatorname{Aut}(G)\cong\operatorname{Aut}(P)\times\operatorname{Aut}(Q)\), so
\[
S\cong S_P\times T,
\]
where \(S_P\) is a Sylow \(p\)-subgroup of \(\operatorname{Aut}(P)\) and \(T\) is a Sylow \(p\)-subgroup of \(\operatorname{Aut}(Q)\). The centre of a direct product is the product of the centres. Each nontrivial \(p\)-group has nontrivial centre, so if both factors were nontrivial then \(|Z(S)|\ge p^2\). Lemma 1 forbids this for a group of maximal class. \(\operatorname{Inn}(P)\) is a normal \(p\)-subgroup of \(\operatorname{Aut}(P)\), so it is contained in \(S_P\). It is isomorphic to \(P/Z(P)\) and has order \(p^{n-1}\ge p^2\). Thus \(T=1\) and \(S\cong S_P\) has maximal class.

If \(n\ge 4\), this contradicts Proposition 6. If \(n=3\) and \(P\not\cong D_8\), Lemma 7 says that \(\operatorname{Aut}(P)\) is not nilpotent. In a cycle of nilpotent groups the next term \(\operatorname{Aut}(G)\) is nilpotent, and \(\operatorname{Aut}(P)\) is isomorphic to a direct factor of \(\operatorname{Aut}(G)\), so this case is impossible. The remaining case is \(P\cong D_8\), where \(\operatorname{Aut}(P)\cong D_8\) and \(S\cong D_8\).

Therefore, in a cycle of nilpotent groups, two consecutive Sylow \(p\)-subgroups are both of maximal class only if both are isomorphic to \(D_8\). A periodic sequence of maximal-class \(p\)-groups under \(\operatorname{Aut}\) is the special case in which every term is a \(p\)-group, and the same argument leaves only the constant sequence \(D_8\).

(The constant sequence \(D_8\) is also the only nilpotent cycle in which every Sylow has prime centre, by O2. The new information is the prohibition on a single maximal-class step. O2 does not give it: a prime-centre group of class at least \(3\) may satisfy \(|\operatorname{Aut}(P)|>|P|\) and still have a prime-centre successor, so long as some other level has centre of order at least \(p^2\).)

## Computational checks

These checks are sanity checks and an exhaustive small-order survey. They are not hypotheses of the proof. All were run in GAP 4.16.1 as
`timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g <script> < /dev/null`
inside the Cygwin shell, with `TERM=xterm`. Transcripts are the adjacent `.out` files.

* `O6_check2.g` tests Lemma 1, Lemma 2 and Lemma 4 on every maximal-class group of order \(2^a\) (\(3\le a\le 7\)), \(3^b\) (\(3\le b\le 5\)), \(5^3\), \(5^4\) and \(7^3\): centre of order \(p\) contained in the derived subgroup, abelianisation \(C_p^2\), \(|Z(G/Z)|=p\) for order at least \(p^4\), exactly \(p^2\) central automorphisms, intersection with the inner group of order \(p\) for order at least \(p^4\) and of order \(p^2\) for order \(p^3\), normality of that subgroup when the automorphism group is a \(p\)-group, and failure of maximal class for the automorphism group when the order is at least \(p^4\). Output: `total=34 bad=0`.

* `O6_families2.g` records \(|\operatorname{Aut}|\) for the dihedral, quaternion and semidihedral families through order \(256\), and for every maximal-class group of order \(p^3\) and \(p^4\) with \(p\in\{3,5,7\}\) and \(p\in\{3,5\}\) respectively. The only case in which the automorphism group is a maximal-class \(p\)-group is \(D_8\). Dihedral and generalised quaternion groups of order at least \(16\) have automorphism group a \(2\)-group which is not of maximal class, so the theorem does not claim that the automorphism group fails to be a \(p\)-group.

* `O6_check1.g` scans every noncyclic group of order \(3^a\) (\(3\le a\le 6\)), \(5^b\) (\(3\le b\le 4\)) and \(7^3\). The only groups whose automorphism group is a \(p\)-group are \(30\) groups of order \(729\), and for each of them \(|\operatorname{Aut}|\ge 2187=3|G|\). None has maximal class (maximal class at order \(729\) would mean class \(5\); the hits have class \(2\), \(3\) or \(4\)). A cyclic group of order \(p^k\) has automorphism group of order \(p^{k-1}(p-1)\). The two groups of order \(p^2\) are \(C_{p^2}\) and \(C_p^2\), and \(|\operatorname{Aut}(C_p^2)|=|\operatorname{GL}(2,p)|=(p^2-1)(p^2-p)\) is divisible by \(p-1\). Noncyclic groups of the scanned orders are covered by the scan. Consequently the only automorphism cycle of \(3\)-groups with every member of order at most \(729\) is the trivial group, and the same holds for \(5\)-groups of order at most \(625\) and \(7\)-groups of order at most \(343\).

* The census files `search/out/ag_n_*.txt` contain every SmallGroups identifier of \(2\)-power order from \(2\) to \(256\) (line counts \(1,2,5,14,51,267,2328,56092\)). No line flagged `big` has \(2\)-group automorphism order at most \(256\). The \(141\) edges that remain inside \(2\)-groups of order at most \(256\) are listed in `O6_edges.g` and recomputed by `O6_check3.g` (`verified_edges=141 bad=0`, including `IdGroup` of the automorphism group). Following those verified edges, `O6_cycles_from_edges.g` finds a single cycle, the fixed point \((8,3)\cong D_8\). A cyclic group \(C_{2^k}\) has automorphism group of order \(2^{k-1}\) for \(k\ge 2\), and \(\operatorname{Aut}(C_2)\) is trivial, so the only cycle through a cyclic \(2\)-group is the trivial group. Thus the only automorphism cycles of \(2\)-groups in which every member has order at most \(256\) are the trivial group and the constant sequence \(D_8\).

## Relevance

A search for a nonconstant nilpotent cycle may discard every branch in which a Sylow subgroup of maximal class is sent to another Sylow subgroup of maximal class, except the known fixed point \(D_8\). In particular no odd \(p\)-group of maximal class is followed by a \(p\)-group of maximal class. The obstruction does not remove dihedral, quaternion or semidihedral \(2\)-groups from the search: their automorphism groups are \(2\)-groups, but not of maximal class, and a later level may still have centre of order at least \(4\) and class at least \(3\), which is the residual case left open by O2.
