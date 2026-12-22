# Verifier review — track NO, round 1

The Case 1 disproof is valid, including its extension to finite groups. The draft does not prove the main NO claim. The results below also exclude Case 2 with abelian kernels and the class-at-most-two, three-generator subcase.

## Issues

1. **Open — §5, lines 160–174 (scope of the result).** Theorem 4 does not address Case 2. In that case, a minimum-order element outside \(N\) lies in \(K\) and its square lies in \(D\), where the profile identity for \(N\setminus D\) gives no information. The proposed homomorphism counts and iteration on smaller cyclic-quotient kernels are research directions, not established obstructions.
2. **False empirical claim, minor impact — §2, lines 87–89 (“in all 11,136 Case 1 configurations … the odd overgroup was \(K\)”).** The number 11,136 counts only the Case 1 configurations with a matching pair. The data emitter in `search/analyze.g` records `KMisAG` only for configurations with a matching pair. Enumerating the groups behind all 655 all-distinct records assigns 7 to Case 1 and 648 to Case 2. For example, in \(\mathrm{SG}(128,78)\) there is a Case 1 pair with \(M\cong N\cong\mathrm{SG}(32,23)\), \(K\cong\mathrm{SG}(64,79)\), and other overgroups \(\mathrm{SG}(64,24)\) and \(\mathrm{SG}(64,5)\). Theorem 4 correctly shows that \(K\) differs from both others, regardless of whether a pair exists.
3. **Minor — §4, lines 154–156 (“no argument that uses only element-order counts … can exclude Case 2”).** State the precise obstruction: the two *aggregate profile equalities* together with the Case 2 quotient structure are consistent. The identified tuple is not a witness: both the kernel isomorphism and the overgroup isomorphisms fail. It does not rule out using refined order counts (for example, on additional characteristic subgroups), or consequences of the actual isomorphism hypotheses combined with order counts.
4. **Minor — §2, lines 98–105 (generator bound and attribution).** Explicitly exclude \(d(P)<2\) by the elementary abelian quotient of rank two, or observe that the Case 2 quotient \(C_4\times C_2^2\) needs three generators (its mod-squares quotient is \(C_2^3\)). The attribution can cite [the original comments](https://mathoverflow.net/posts/163306/comments): Yassine Guerboussa, Apr. 16, 2014, 19:06 UTC (two-generator/Burnside suggestion) and Apr. 17, 2014, 10:12 UTC (full linear action); Jeremy Rickard, Apr. 17, 2014, 12:46 UTC (reported Magma calculation, not a proof).
5. **Limitation — §5, lines 172–174 (prospective abelianization separator).** Abelianization alone already fails with actual isomorphic kernels, contrary to the blanket Case 2 abelianization claim in `CONTEXT.md`. In \(\mathrm{SG}(128,696)\) there is a Case 2 pair with \(M\cong N\cong\mathrm{SG}(32,22)\) and overgroups \(\mathrm{SG}(64,90),\mathrm{SG}(64,61),\mathrm{SG}(64,90)\), all of abelianization \(C_2^2\times C_4\). Any proof using this invariant must add another discriminator.
6. **Minor — §2, lines 89–90 (weakening).** Specify that this weakens the profile hypothesis on \(M,N\), not the assumption on \(K,G\) used for contradiction. The proof actually uses only \(\nu_{n/2}(M\setminus D)\ge \nu_{n/2}(N\setminus D)\).
7. **Minor — §3, lines 114–115 (“the index-2 subgroup of \(N\)”).** It is the unique index-two subgroup of \(N\) *containing \(D\)*, not necessarily the unique index-two subgroup of \(N\). The containment in the lemma is unaffected.

## Independently checked arguments

- **Lemma 1.** In the quotient by \(N\), the three lines meet in zero and every nonzero point lies on exactly one of them. Each element of \(N\) contributes three times to the sum and each other element once. For subgroup or homomorphism counts this only covers subgroups/images not surjecting onto \(P/N\); the missing terms cannot be silently dropped.
- **Lemma 2.** The order in the cyclic quotient divides the element order, and an odd class in \(C_4\) has square the unique nonidentity even class. In a finite \(2\)-group all maximal subgroups contain \(\Phi(P)\), so \(M\Phi(P)\le K\). Equality follows because the quotient by \(M\Phi(P)\) is elementary abelian, and the only nontrivial elementary abelian quotient of \(C_4\) is \(C_2\).
- **Lemma 3.** The kernel of the map to the product of quotients is \(D\). Neither kernel contains the other, and the image of \(N\) in \(P/M\) is either of order two or the whole quotient. In Case 1, the order-eight image is abelian and has both required quotients, so it is \(C_4\times C_2\); the two non-\(K\) overgroups descend to its two cyclic subgroups of order four. In Case 2, the image has order sixteen, equal to the order of the product. These arguments do not use that \(P\) is a \(2\)-group.
- **Theorem 4.** For a proposed \(G\ne K\) with the profile of \(K\), subtract the profile of \(N\) and use \(M\setminus D\subset K\setminus N\). If \(x\in G\setminus N\) has minimum order \(n\), then \(xD\) is a generator of \(G/D\), so \(4\mid n\) and \(x^2\in N\setminus D\) has order \(n/2\). Profile equality for the two kernels forces a member of that order in \(M\setminus D\), hence in \(K\setminus N\), hence in \(G\setminus N\). This is the required contradiction. No inclusion of \(M\setminus D\) in \(G\setminus N\) was assumed.
- **Corollary 5.** The theorem leaves only Case 2, whose quotient needs three generators. In product coordinates \(M/D\) is the elementary abelian factor and \(N/D\) the cyclic one.
- **Lemma 6.** Squaring in \(\mathbb Z/4\times C_2^2\) sends \((s,v)\) to \((2s,0)\). In fact \(\Phi(P)D=K\cap N\): the draft proves containment, and a square of a lift of \((1,0)\) supplies the nonzero class. If \(d(P)=3\) this gives \(\Phi(P)=K\cap N\), since both groups have index eight.
- **Lemma 7(a–d).** The profile subtraction at \(D\) transfers the lower bound from \(M\setminus D\) to \(N\setminus D\). Odd first coordinates square into \(N\setminus D\), so cannot attain the minimum outside \(N\). Subtracting \(N\) from each overgroup forces the positive minimum count to be equal across the three pieces. At that order, only the even nonidentity coset contributes on the \(N\setminus D\) side, yielding the claimed relation with the three \(M\setminus D\) cosets.

## New partial results

### A. Case 2 requires minimum-order torsion not to be a subgroup

Assume the two profile equalities of Lemma 7 and let \(2^m\) be the minimum order outside \(N\). Write
\[
E=\{x\in P:x^{2^m}=1\}.
\]
By Lemma 7(b), \(E\subseteq K\). Suppose \(E\) is a subgroup and write \(H\) for its image in \(K/D\). In the Case 2 coordinates \(K/D=U\times W\) with \(U=M/D\cong C_2^2\) and \(W=(K\cap N)/D\cong C_2\). By Lemma 7(c) there is an element of \(E\) over each of the three nonzero points of \(P/N\cong U\), so \(H\) surjects onto \(U\). Thus \(|H|=4|H\cap W|\). But projection onto \(W\) gives \(|H\cap U|\ge |H|/2=2|H\cap W|\). The images of \(E\cap M\) and \(E\cap N\) are respectively \(H\cap U\) and \(H\cap W\), both with kernel \(E\cap D\). Equality of the profiles of \(M,N\) gives \(|E\cap M|=|E\cap N|\), a contradiction.

In particular \(K\) cannot be abelian. More generally, if \(K\) has class at most two and \(\exp(K')\mid 2^{m-1}\), then \(x\mapsto x^{2^m}\) is a homomorphism on \(K\), by the central commutator power formula and \(2^{m-1}\mid\binom{2^m}{2}\). Its kernel is \(E\), also impossible. The formula follows by commuting a factor of \(x\) past the accumulated powers of \(y\) at each multiplication of \(xy\); centrality permits collecting the \(1+\cdots+(2^m-1)\) commutator factors.

### B. No witness with abelian \(N\) (or central \(D\))

By Theorem 4, consider Case 2. If \(N\) is abelian then so is \(M\), and \(D\) commutes with both, so \(D\le Z(P)\) because \(P=MN\). Conversely, central \(D\) makes \(N\) abelian because \(N/D\) is cyclic, and then \(M\cong N\) is abelian as well. Choose \(a\in N\) lifting a generator of \(N/D\), so \(K=\langle M,a^2\rangle\). For \(x\in M\), both \(x^2\) and \([a,x]\) lie in central \(D\). Hence \(1=[a,x^2]=[a,x]^2=[a^2,x]\). Thus \(K\) is abelian, forbidden by A.

In particular there is a proof independent of the catalogue that no \(P\) of order at most 32 works: in Case 2, \(D\) then has order at most two, and a normal subgroup of order at most two is central.

### C. No witness of class at most two with \(d(P)=3\)

In Case 2 put \(A=P'\), central, and choose \(a\in N,\ b,c\in M\) whose images generate the cyclic factor and the two lines of the elementary abelian factor, respectively. They span \(P/(K\cap N)=P/\Phi(P)\) by Lemma 6 and the index-eight observation. They generate \(P\) since a proper generated subgroup would be contained in a maximal subgroup, which also contains \(\Phi(P)\). Modulo \(A\) they commute, and the kernel of the map to \(P/D\) consists exactly of products with exponents divisible by four for \(a\) and by two for \(b,c\). Thus \(D=\langle a^4,b^2,c^2,A\rangle\).

With the convention \([x,y]=x^{-1}y^{-1}xy\), put \(u=[a,b],\,v=[a,c],\,w=[b,c]\). Then \(A=\langle u,v,w\rangle\). Indeed these are central, and killing them makes the generating triple commute. We have \(N=\langle a,b^2,c^2,A\rangle\), \(M=\langle b,c,a^4,A\rangle\), and the three overgroups have the form \(G_l=\langle N,l\rangle\) for \(l=b,c,bc\). Bilinearity of central commutators gives
\[
N'=\langle u^2,v^2,w^4\rangle,\quad M'=\langle u^4,v^4,w\rangle,\qquad
G_b'=\langle A^2,u\rangle,\quad G_c'=\langle A^2,v\rangle,\quad G_{bc}'=\langle A^2,uv\rangle .
\]
For the last equality, the commutators of \(bc\) with \(b^2,c^2\) give \(w^{\pm2}\), and \(u^2,v^2\) are already in \(N'\); adjoining \([a,bc]=uv\) yields the formula. The first two overgroup formulas likewise contain \(w^2\) from commuting the new generator with the square of the other generator.

If \(A=1\) or \(A\) has exponent two, then \(N'=1\); kernel isomorphism makes both kernels abelian, so B applies. Otherwise write \(\exp(A)=2^e\) with \(e\ge2\). As \(N'\le A^2\), \(N'\) and hence \(M'\) have exponent at most \(2^{e-1}\). In particular \(w^{2^{e-1}}=1\), so at least one of \(u^{2^{e-1}}\) or \(v^{2^{e-1}}\) is nontrivial. The \(2^{e-1}\)-power subgroups of the three \(G_l'\) are generated by \(u^{2^{e-1}},v^{2^{e-1}},(uv)^{2^{e-1}}\), respectively. Isomorphism of the overgroups makes their sizes equal, so these three elements are all nontrivial. The first two are distinct involutions in the abelian group \(A\), and thus generate a subgroup of order four. This subgroup is exactly the \(2^{e-2}\)-power subgroup of \(N'\). But the \(2^{e-2}\)-power subgroup of \(M'\) is generated by \(w^{2^{e-2}}\), of order at most two. This contradicts \(M'\cong N'\).

### D. An exact abelianization-size identity

Let \(B=N/N'\). If \(x_i\in G_i\setminus N\), conjugation by \(x_i\) induces an automorphism \(\alpha_i\) of \(B\), independent of the choice of lift, and \(\alpha_i^2=1\) since \(x_i^2\in N\). As \(G_i\) is generated by \(N,x_i\), the image of \(G_i'\) in \(B\) is exactly \((\alpha_i-1)B\): those commutators are generated by the images of \([n,x_i]\), and factoring them out makes the generators commute. Consequently
\[
|G_i:G_i'| = 2\,|B/(\alpha_i-1)B| = 2\,|\ker(\alpha_i-1)|.
\]
This is a necessary equality of three fixed-point counts for a witness, not a proof of inequality. It does not determine the abelianization type, since the class of \(x_i^2\) also governs the extension of the coinvariants by \(C_2\).

In particular, the action of \(P/N\) on \(B\) must be trivial or faithful: if its image has order two, exactly one of the three nonzero quotient elements acts trivially, with fixed subgroup \(B\), while the other two have a proper fixed subgroup.

## GAP verification

`verify_1.g` is independent of the draft scripts: it computes the quotient kernels via the abelianization, deduplicates them, checks the structural and profile assertions, and identifies isomorphism types using the Small Groups library. It also checks the minimum-torsion obstruction on the aggregate profile matches, the derived subgroup formulas on the applicable class-at-most-two configurations, and the fixed-point formula. The `FAIL class-2 d=3 derived obstruction` records refute a deliberately stronger trial claim that distinct derived subgroup types always suffice. In \(\mathrm{SG}(64,61)\) and \(\mathrm{SG}(64,62)\) all three derived subgroups can be \(C_2\) with isomorphic kernels; this is the exponent-two branch of C, handled by the abelian-kernel obstruction, not by derived subgroup types alone. `verify_1_targets.g` and `.out` isolate these and the two empirical corrections above.

The independent run exhausts orders 8, 16, 32, and 64, and samples order 128 at IDs 696, 1614, and 1615 and order 256 at IDs 1–64. Through order 64 it reproduced all 1,478 Case 1 kernel-profile matches, with no overgroup of the same profile as \(K\), and all 1,424 Case 2 kernel-profile matches, each with exactly one pair of matching overgroup profiles. At the selected order-128 groups it found 40 Case 2 matches of both aggregate profile conditions (8 in ID 1614, 32 in ID 1615); none have isomorphic kernels. These check Lemma 7 on nonempty inputs. The order-256 sample contributes only Case 1 configurations. No verification for the draft lemmas failed.

The pre-existing order-256 witness search (`search/search.g`, `search/out/triple_8_w0.txt`) has 29 contiguous completed ranges covering all 56,092 library groups. It reports 16,984 triples of isomorphic overgroups, no kernel matches, and no hits. The coverage and screening logic were checked; this is prior search evidence, not an independent rerun of all order-256 groups.
