# Audit of r6_yes review 2 — grok-4.7

Independent sceptic audit of the three load-bearing claims that `review_2.md` lists as proved. The draft finds no witness and does not solve the question; this note does not either. GAP 4.16.1 spot-checks are in `audit_check.g`. No process was stopped.

Claims audited, in load-bearing order for later rounds:

1. Theorem 8 and Corollary 9: if the three subgroups \(H_i=M\cap G_i\) are isomorphic, then \(N\) is a witness of order \(|P|/4\). A minimal witness therefore admits no cycling automorphism stabilising \(M\), and every fixed-kernel symmetric witness has \(|P|\ge 4096\).
2. The reviewer's theorem: every Case-2 witness has \(R(N)<R(P)\) and \(C_P(N)=Z(N)\), where \(R(X)=\gamma_3(X)(X')^2\).
3. Orbit control: if \(m\) is the \(\langle\tau\rangle\)-orbit length of \(M\) and \(d\) is that of \(D\), then \(d\mid m\), and a minimal witness has \(3\mid m\). If \(3\nmid d\) then \(m/d\in\{1,3\}\), necessarily \(3\) when the witness is minimal. If \(3\mid d\) then \(m/d\in\{1,2\}\).

## 1. Theorem 8 — holds

**Claim.** Let \((P,M,N)\) be Case 2 with \(M\cong N\), and let \(H_i=M\cap G_i\). These are the three subgroups strictly between \(D\) and \(M\). If \(H_1\cong H_2\cong H_3\), then for any isomorphism \(\varphi:M\to N\) the triple \((N,D,\varphi(D))\) satisfies every hypothesis of the problem, and has order \(|P|/4\). Isomorphism of the \(G_i\) is not used.

**Re-derivation.** Case 2 gives \(D\trianglelefteq P\), \(N/D\cong C_4\) and \(M/D\cong C_2^2\). The isomorphism \(M/D\cong P/N\) is induced by \(MN=P\). Each \(G_i/N\) is a line of \(P/N\), so \(MG_i=P\) and
\[
|M:M\cap G_i|=|P:G_i|=2.
\]
Thus each \(H_i\) contains \(D\) and has index 2 in \(M\). The three lines are distinct, so the three \(H_i\) are exactly the three subgroups strictly between \(D\) and \(M\).

\(D\trianglelefteq M\) because \(N\trianglelefteq P\). Hence \(\varphi(D)\trianglelefteq N\). Also \(N/D\cong C_4\) and \(N/\varphi(D)\cong M/D\cong C_2^2\). These quotients differ, so \(D\neq\varphi(D)\). The subgroups of \(N\) strictly between \(\varphi(D)\) and \(N\) are exactly the \(\varphi(H_i)\). Each has index 2 in \(N\), so each is normal in \(N\). They are pairwise isomorphic by hypothesis. Therefore \((N,D,\varphi(D))\) meets the problem statement. Finally \(|P:N|=4\).

No extension of \(\varphi\) to \(P\) is required, and the \(G_i\) need not be isomorphic. If they are, and some \(\beta\in\operatorname{Aut}(M)\) fixes \(D\) and induces an element of order 3 on \(M/D\), then \(\beta\) cycles the three lines of \(M/D\cong C_2^2\) (the order-3 elements of \(\mathrm{GL}_2(2)\) are 3-cycles on the three nonzero vectors). So the \(H_i\) are isomorphic and Theorem 8 applies. A cycling \(\tau\) with \(\tau(M)=M\) restricts to such a \(\beta\). A minimal witness therefore has non-isomorphic \(H_i\), and in particular no cycling automorphism stabilising \(M\).

The bound \(|P|\ge 4096\) uses only this descent and the exhaustive exclusion through order 512 recorded in `CONTEXT.md`. That exclusion was not rerun here. Given it, the smaller witness has order at least 1024, so the original has order at least 4096.

**GAP.** `audit_check.g` enumerates Case-2 pairs with \(M\cong N\) at order 32 by normal subgroups, independently of `EvTriples`. It finds 80 triples, matching `t10check.out` and `review_2_lines.out`, and 0 with all three \(H_i\) isomorphic. On each triple the three intersections \(M\cap G_i\) are exactly the three index-2 subgroups of \(M\) containing \(D\). This is support for the bijection, not a proof, and it does not reach order 1024.

## 2. Centralizer theorem — holds

**Claim.** For a Case-2 witness, \(R(N)<R(P)\) and \(R(M)<R(P)\). Consequently \(C_P(N)=Z(N)\): conjugation induces an injection \(P/N\to\operatorname{Out}(N)\).

**Re-derivation of the strict inequality.** \(R\) is isomorphism-invariant and monotone under inclusion, because \(\gamma_3(X)=[X',X]\le[Y',Y]\) and \((X')^2\le(Y')^2\) whenever \(X\le Y\). Thus \(|R(M)|=|R(N)|\). If \(R(N)=R(P)\), then \(R(M)=R(P)\) as well, and \(N\le G_i\le P\) forces \(R(G_i)=R(P)\). Hence \(R(P)\le D\). The subgroup is characteristic, and every isomorphism among \(M\), \(N\) and the \(G_i\) preserves it, because each of those groups has the same \(R\)-image. The quotient is again a Case-2 witness, now of class at most 2 with derived subgroup of exponent dividing 2.

That quotient is impossible. Work in it, and write \(S_k=\{x:x^{2^k}=1\}\) for \(k\ge 2\). The class-2 formula \((xy)^{2^k}=x^{2^k}y^{2^k}[y,x]^{\binom{2^k}{2}}\) has \(\binom{2^k}{2}=2^{k-1}(2^k-1)\) divisible by 2, so the commutator term is 1. Thus \(x\mapsto x^{2^k}\) is a homomorphism and \(S_k\) is a subgroup. Let \(k\ge 2\) be least with \(S_k\not\le M\). Such a \(k\) exists because the exponent is finite. Isomorphism gives \(|S_k\cap M|=|S_k\cap N|\). If \(S_k\le N\), that equality forces \(S_k\le M\), a contradiction. So the image of \(S_k\) in \(P/N\) is nontrivial. It is not a line: otherwise \(S_k\) would lie in exactly one \(G_i\), and the isomorphism-invariant counts \(|S_k\cap G_i|\) would differ. The image is therefore all of \(P/N\), of order 4. The images in \(P/M\) and \(P/N\) have equal order, because the two intersections with \(S_k\) have equal order. Hence \(S_k\) also covers \(P/M\).

Choose \(x\in S_k\) generating \(P/M\). Then \(x^2\notin M\). If \(k>2\), then \(x^2\in S_{k-1}\setminus M\) with \(k-1\ge 2\), contradicting minimality. So \(k=2\), and \(z=x^2\) is an involution outside \(M\). The review does not say why \(z\in N\). It is true, and it uses Case 2: \(P/D\cong C_4\times C_2^2\) is abelian, so the square of every element outside \(K\) lands in the unique order-2 subgroup of \(N/D\). Thus \(z\in N\setminus M\). Class 2 and \(\exp(P')\mid 2\) give \([z,y]=[x,y]^2=1\), so \(z\) is central.

A central involution in \(N\setminus M\) is impossible in any Case-2 witness, by the counting argument below. That argument does not need class 2. Applied inside the quotient, it kills \(R(N)=R(P)\). The same conclusion with \(M\) and \(N\) exchanged gives \(R(M)<R(P)\).

**Re-derivation of \(C_P(N)=Z(N)\).** Suppose \(x\in C_P(N)\setminus N\). Then \(G=\langle N,x\rangle\) is the line of \(xN\), and \(x^2\in N\) because \(P/N\) has exponent 2. Also \(x^2\) centralizes \(N\), so \(x^2\in Z(N)\). Every element of \(G\) is \(nx^\varepsilon\), and it centralizes \(N\) if and only if \(n\in Z(N)\). Thus \(Z(G)=Z(N)\langle x\rangle\), of order \(2|Z(N)|\). Every \(G_j\) has this center order. The intersection of \(Z(G_j)\) with \(N\) lies in \(Z(N)\), so \(Z(G_j)\not\le N\). A representative of each line therefore centralizes \(N\), and \(P=NE\) with \(E=C_P(N)\).

Elementwise, \([N,E]=1\) and \(E\cap N=Z(N)\). The quotient \(E/Z(N)\cong P/N\cong C_2^2\), so \(E'\le Z(N)\). Moreover \(Z(N)\) centralizes both \(N\) and \(E\), hence \(Z(N)\le Z(P)\) and \(E'\le Z(P)\). Every element of \(E\) squares into \(Z(N)\). For \(e,f\in E\) the subgroup they generate has class at most 2, so \([e,f]^2=[e^2,f]=1\). Thus \(\exp(E')\mid 2\). Commutators between \(N\) and \(E\) vanish, so
\[
P'=N'E',\qquad \gamma_3(P)=[N',N]=\gamma_3(N).
\]
An arbitrary element of \(P'\) is \(n'e'\) with \(e'\) central of order dividing 2, and \((n'e')^2=(n')^2\). Hence \((P')^2=(N')^2\), so \(R(P)=R(N)\), contradicting the strict inequality. Therefore \(C_P(N)=Z(N)\). The kernel of \(P/N\to\operatorname{Out}(N)\) is \(NC_P(N)/N\), which is trivial.

**Consequence the review draws, confirmed.** If \(\sigma\) cycles \(P/N\), fixes \(M\) and centralizes \(D\), Lemma 2 of the draft gives \(C_N(\sigma)=N\). For \(x\notin N\), the element \(x^{-1}\sigma(x)\) centralizes \(N\) and lies outside \(N\), because \(\sigma\) fixes no nonzero vector of \(P/N\). Proposition 10 is therefore impossible at every order, not a construction target. The same identity kills every central product \(B\circ_u Q_8\): the image of \(Q_8\) centralizes the image of \(B\), the three overgroups of that image are isomorphic by an order-3 automorphism of \(Q_8\) fixing the center, and every homomorphism onto \(C_4\) is already surjective on the image of \(B\) because \(Q_8^{\mathrm{ab}}\) has exponent 2. The resulting kernel is a Case-2 \(C_4\)-kernel. It cannot be isomorphic to \(B\).

**GAP.** On \(\mathrm{SG}(32,21)\) one Case-2 pair with isomorphic kernels has \(|C_P(N):Z(N)|=4\), \(R(P)=R(N)\), and two overgroup types \((16,2),(16,10),(16,2)\), as the review says. Across all 80 order-32 pairs, 48 have \(C_P(N)\) surjective onto \(P/N\), and every one of those 48 has \(R(P)=R(N)\). Among central products of groups of order at most 32 that admit a quotient \(C_4\), there are 122 choices of central involution, 0 failures of \(R(P)=R(B)\), 1052 kernels of maps onto \(C_4\), every one of them Case 2, and 0 isomorphic to the base. This includes kernels that do not contain the identified involution. It supports the identities; it is not a census past order 128.

## 3. Orbit control — holds

**Claim.** Let \(\tau\) be cycling, \(m\) the orbit length of \(M\), and \(d\) the orbit length of \(D\). Then \(d\mid m\). In a minimal witness, \(3\mid m\). The ratio \(m/d\) lies in \(\{1,3\}\) if \(3\nmid d\), and in \(\{1,2\}\) if \(3\mid d\). A minimal witness with \(3\nmid d\) has \(m/d=3\).

**Re-derivation.** Cycling means \(\tau(N)=N\) and the image of \(\tau\) in \(\operatorname{Aut}(P/N)\cong\mathrm{GL}_2(2)\) has order 3. If \(\tau^k(M)=M\), then \(\tau^k(D)=\tau^k(M\cap N)=D\). So the stabilizer of \(M\) is contained in the stabilizer of \(D\), and \(d\mid m\).

If \(3\nmid m\), the image of \(\tau^m\) in \(\operatorname{Aut}(P/N)\) still has order 3, and \(\tau^m\) fixes \(M\). Its restriction cycles the three lines of \(M/D\), so the \(H_i\) are isomorphic. Theorem 8 then produces a witness of order \(|P|/4\). A minimal witness therefore has \(3\mid m\), whether or not \(D\) is invariant.

Now \(\tau^d\) fixes \(D\) and \(N\), so it acts on \(P/D\cong C_4\times C_2^2\) and on \(\Omega_1(P/D)\cong C_2^3\). The axis \(L=\Omega_1(N/D)\) is the unique involution of \(N/D\cong C_4\), so the induced action on \(L\) is trivial. The quotient \(\Omega_1(P/D)/L\) is equivariantly isomorphic to \(P/N\). In a basis adapted to \(L\), the action of \(\tau^d\) is block triangular,
\[
B=\begin{pmatrix}1&v\\0&A\end{pmatrix},
\]
where \(A\) is the action on \(P/N\).

If \(3\nmid d\), then \(A\) still has order 3, so \(A^3=1\) and \(1+A+A^2=0\). Hence \(B^3=1\), independently of \(v\). The subspace \(M/D\le\Omega_1(P/D)\) therefore has \(\langle\tau^d\rangle\)-orbit length dividing 3, and \(m/d\in\{1,3\}\). Minimality forbids \(m/d=1\), because that would give \(3\nmid m\).

If \(3\mid d\), then \(A=1\). In characteristic 2, \(B^2=1\) for every \(v\), so \(m/d\in\{1,2\}\). Both values are compatible with \(3\mid m\). In particular \(m/d=1\) does not make \(\tau^d\) cycling: its image on \(P/N\) is trivial. Theorem 8 does not fire. This case, and \(m/d=2\), stay open.

**GAP.** All four extension classes over \(\mathbb F_2\) satisfy \(B^3=I\) for the order-3 companion matrix, and \(B^2=I\) when the quotient block is trivial: `matrix failures 0`. The review's two orbit examples reprint as \((|M\text{-orbit}|,|D\text{-orbit}|)=(3,3)\) and \((4,4)\), with \(D\) moved in both. The second has \(d=4\), so \(3\nmid d\), and \(m/d=1\); \(\tau^4\) has order 3 and fixes \(M\). That is allowed for a non-witness. The kernels are not isomorphic, so it does not touch Theorem 8.

## What the verifier missed

- In the \(R\)-quotient argument, surjectivity of \(S_k\) onto \(P/M\) is only the equal-order comparison \(|S_k/(S_k\cap M)|=|S_k/(S_k\cap N)|\). The sentence "maps onto both quotients by equal indices" hides it. The conclusion is right.
- The same paragraph asserts \(z=x^2\in N\setminus M\) without using that \(P/D\) is abelian. The square of an element outside \(K\) is the unique involution of \(N/D\). The line is missing; the claim is true.
- The counting that forbids a central involution in \(N\setminus M\) never uses class 2 or \(\exp(P')\mid 2\). Centrality of \(z\) gives \((zd)^2=d^2\), Lemma A puts every solution of \(x^2=1\) in \(K=M\times\langle z\rangle\), and the same cover argument gives \(3\mid I(D)\). If \(T(D)'=1\), then \(T(D)\) would be elementary abelian of order \(I(D)\), a 2-power divisible by 3. The common derived subgroup \(L=T(D)'=T(M)'=T(N)'=T(G_i)'=T(P)'\) is characteristic, nontrivial, and contained in \(D\). Quotienting preserves the witness and the central involution. So no Case-2 witness, of any class, has a central involution in \(N\setminus M\). Combined with \(C_P(N)=Z(N)\), no witness has a central involution outside \(M\): the case \(z\notin N\) is an external centralizer. The review proves the counting only inside the class-2 quotient and does not state this.
- That strengthening fills the compressed sentence on \(z^2\). If a split complement \(\langle z\rangle\cong C_4\) had \(z^2\) acting trivially on \(D\), the smaller witness from Theorem 8 would have a central involution outside its \(C_4\)-kernel. The two-case split above forbids it, so the \(C_4\) action on \(D\) has order 4. The printed reason "central involution in \(N\setminus D\)" names the whole smaller group, not its \(C_2^2\)-kernel. The conclusion survives.
- "Faithfully in \(\operatorname{Out}(D)\)" for \(A_4\) is not the normal-subgroup sentence alone. That sentence gives an injection \(A_4\to\operatorname{Aut}(D)\). Passage to \(\operatorname{Out}(D)\) uses that \(\operatorname{Inn}(D)\) is a 2-group, so an order-3 element acting innerly acts trivially, together with \(C_M(D)=Z(D)\) for the Klein subgroup. Both are available. The conclusion is right.
- `review_2.out` does not say that \(M\) and \(D\) have lengths 3 and 4 respectively. The two constructions have orbit lengths \((3,3,3)\) and \((4,4,3)\) for \((M,D,G_1)\). This audit reprints \((3,3)\) and \((4,4)\). Length 3 occurs with \(D\) moved. The draft's "length 3 only when \(D\) is invariant" is false; the review's correction of that sentence is right, but its citation of the log is not.
- `review_2.g` counts only those \(C_4\)-kernels of \(B\circ Q_8\) that contain the identified involution. The prose claim is about every surjection onto \(C_4\). The centralizer proof covers the missing kernels. The fuller count in `audit_check.g`, through base order 32, found 1052 such kernels and 0 isomorphisms. The printed zero in `review_2.out` is therefore narrower than the sentence it is asked to support.

None of these is a false conclusion of the three claims. The review already caught the draft's "classified" reading of Proposition 10, the reversed orbit sentence, the bookkeeping of the 24 bases, and the false shortcut from a trivial \(A_4\)-action to \(P'=M'\).

## Not claimed

No witness. Theorem 8 does not make the three \(H_i\) isomorphic when a cycling automorphism moves \(M\). The ratios \(m/d=1\) and \(m/d=2\) with \(3\mid d\) remain open, as does every asymmetric configuration. The order-32 scan and the central-product check through base order 32 do not reach the known minimal order \(|P|\ge 1024\). The bound \(|P|\ge 4096\) for a fixed-kernel symmetric witness is only as strong as the order-512 exclusion in `CONTEXT.md`.
