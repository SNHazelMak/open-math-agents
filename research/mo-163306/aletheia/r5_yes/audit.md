# Audit of r5_yes review 2 — grok-4.7

Independent sceptic audit of the three load-bearing claims that `review_2.md` lists as proved. The draft is not a solution; this note does not claim one. GAP 4.16.1 spot-checks are `audit_thm.g`, `audit_d8.g`, and `audit_orbit.g`. No process was stopped.

Claims audited, in load-bearing order for later construction rounds:

1. The reviewer's additional theorem (abelian \(\tau\)-stable \(D\) excludes moved kernels, not only the fixed kernel).
2. Theorem 2 (equal \(M\)-coset counts are impossible over abelian \(D\)).
3. Proposition 4 after the Maschke repair (exactly four complementary kernels, \(1+3\)).

Lemma 1 is the engine of Theorem 2 and is checked inside §2, not as a fourth claim. Corollary 3 is Theorem 2 plus one named family. The additional corollary is a one-line consequence of §1 and is not separately load-bearing.

## 1. Additional theorem — holds; the printed proof omits three inferences

**Claim.** If \(MN=P\), \(M\cong N\), \(D=M\cap N\) is abelian, and a cycling automorphism stabilizes \(D\), this is impossible. No hypothesis \(|\tau|=3\) is used, only the draft's definition (order 3 on \(P/N\)).

**Setup, re-derived.** Both quotients abelian gives \(P'\le D\), so \(P\) is metabelian. Repaired Proposition 4 supplies \(W_0\) and the four kernels. The fixed kernel \(M_0\) dies by Theorem 2. For a moved kernel write \(M/D=\{0,w_1,w_2+e,w_3+e\}\) with \(w_1+w_2+w_3=0\), and let \(K\) be the preimage of \(\Omega\).

**Step 1 holds, but two cases are not written.** For a coset with lift \(b\), \([D,b]\) depends only on the coset: \(D\) abelian gives \([d',db]=[d',b]\). It is normal in \(P\) because \(P'\le D\), so conjugates of \(b\) stay in \(bD\). A normal subgroup of order at most 2 is central.

Transport \(D\le N\) to an abelian \(F\trianglelefteq M\) with \(M/F\cong C_4\) and \(F\ne D\).

- If \(DF=M\), then \(D/(D\cap F)\cong C_4\) and \(F/(D\cap F)\cong C_2^2\). For \(z\in D\cap F\) and \(m=df\), \([z,m]=[z,f]=1\), so \(D\cap F\le Z(M)\). Then \([d,f]\in D\cap F\), the map \(d\mapsto[d,f]\) is a homomorphism, and \(f^2\in Z(M)\) forces \([d,f]^2=[d,f^2]=1\). Since the domain modulo the kernel is cyclic, \([D,f]\) is cyclic of order at most 2. \(F\) meets every coset of \(M/D\).
- If \([M:DF]=2\), an element \(f\in F\setminus D\) centralizes \(D\cap F\) of index 2. That alone does **not** bound the commutator. The missing line is: \(D\) abelian and \(D^2\le D\cap F\) give \([d^2,f]=[d,f]^2=1\), so \(|[D,f]|\le 2\). The printed "so again" hides this identity.

The second transport produces abelian \(B\le N\) with \(N/B\cong C_2^2\) and \(a^2\in B\). If \([D:B\cap D]=2\), the same square identity gives \(|J|\le 2\), \(J=[D,a^2]\). If \(DB=N\), write \(a=db\); then \(a^2\in Db^2\) and \([D,b^2]=[D,b]^2=1\), so \(J=1\). Thus \(|J|\le 2\) and \(J\le Z(P)\) in every subcase.

Spanning, which the print compresses into one sentence: \(F\) meets either all three nontrivial cosets of \(M/D\), or exactly one line.

- That line shifted, or the full cover, rotates to all of \(W_0^\#+e\). Pairwise products of those cosets are \(W_0^\#\), and \([d,xy]=[d,y][d,x]^y\) with both factors central of exponent 2 stays in a central exponent-2 subgroup.
- The line \(\langle w_1\rangle\) rotates to \(W_0^\#\) only. It does not produce the \(e\)-cosets. Those come from \(J\), already bounded, and the same identity with \(r\) over \(e\) fills \(W_0^\#+e\).

So \(H=[D,K]\le Z(P)\) has exponent dividing 2. No circularity: \(J\) is bounded before the products are formed. The printed "pairwise sums of the shifted triple" covers only the shifted line.

**Step 2 holds after one upgrade.** For \(c=[x_i,x_j]\), changing lifts by elements of \(D\) and reducing modulo \(H\) gives \(c^a\equiv c\pmod H\), because \(D\) centralizes \(K\) modulo \(H\). The print then writes \(c^{a^2}=c\). The congruence alone gives only \(c^{a^2}\equiv c\pmod H\). The missing line: \(c^a=ch\) with \(h\in H\le Z(P)\) and \(h^2=1\), so \(c^{a^2}=(ch)^a=ch\cdot h=c\). Then \(r\in a^2D\) also fixes \(c\). The map \(W_0\to J\), \(xD\mapsto[x^2,r]\), is well defined because a new lift multiplies the square by an element of \(D^2H\), and \(r\) centralizes \(D^2\) (\([d^2,r]=[d,r]^2=1\)) and \(H\). It is a homomorphism because the cross commutator centralizes \(r\). It is equivariant into a trivial module of order at most 2 (\(\operatorname{Aut}(C_2)=1\)), hence zero on the three-cycle. Thus \([x,r]^2=[x^2,r]=1\).

**Step 3 holds only inside \(j>1\).** If \(j>1\), choose \(r\) over \(e\) with \(r^{2^j}=1\). Class at most 2 on \(\langle x,r\rangle\) and centrality of \([x,r]\) give \((xr)^{2^j}=x^{2^j}r^{2^j}[x,r]^{\binom{2^j}{2}}\). Here \(\binom{2^j}{2}=2^{j-1}(2^j-1)\) is even, so the commutator power is 1. This fails for \(j=1\), where the binomial coefficient is 1. The review places the word "even" inside the \(j>1\) branch only; quoting it unconditionally is wrong. Right multiplication by \(r\) identifies the counts on \(w_i\) and \(w_i+e\). Rotation makes all three \(M/D\) counts equal, contradicting Theorem 2. Hence \(j=1\).

**Step 4 holds.** An involution \(r\) over \(e\) exists because \(y_1>0\) and \(z_1=0\). Then \(c_1(M)>c_1(D)\). The two cosets in \(W_0^\#+e\) have equal counts because \(\sigma\) is transitive on that set and fixes \(D\). If \([M:DF]=2\), every involution lies in the preimage of \(\Omega_1(M/F)\), a single line of \(M/D\). Equal positive counts on both shifted cosets are then impossible, so the line is \(\langle w_1\rangle\) and the shifted counts vanish. If \(DF=M\), Step 1 gives class at most 2 and \(\exp(M')\mid 2\), hence the same for \(N\), so \(a^2\) and \(r\) centralize \(D\). The solutions of \(x^2=1\) in \(N\) are the subgroup \(D[2]\times\langle r\rangle\). The isomorphic copy in \(M\) meets \(D\) in all of \(D[2]\), so its image in \(M/D\) has order 2. Again exactly one nontrivial coset contains involutions, and it cannot be a shifted coset. Rotation of one involution over \(w_1\) supplies involutions \(x_i\) over every \(w_i\). Put \(k_i=[x_i,r]=(x_ir)^2\ne 1\).

**Step 5a holds.** Here \(r\) centralizes \(D\) and \(H=M_i'\) for every \(i\). Then \(x_1x_2x_3\in D\) gives \(k_1k_2k_3=1\), because \(r\) centralizes \(D\) and each \(k_i\) is central, so \((x_1x_2x_3)^r=x_1x_2x_3\,k_1k_2k_3\). For \(c=[x_i,x_j]\), the expansions \([x_i,x_jr]=k_ic\) and \([x_ir,x_j]=ck_j\) land in \(H\). Since each \(k\) is central of order at most 2, \(c=k_ih_1\) and therefore \(k_ik_j\in H\). The third factor is then in \(H\). Symmetry puts every \(k_j\) in \(H\le F_i\), so both \(x_i\) and \(x_jr\) have order dividing 2 in \(M_i/F_i\). The preimage of that order-2 subgroup is \(F_iD^2\): squares of \(DF_i\) land in \(D^2F_i\), and \(D^2\le Z(M_i)\) because \(\exp(M_i')\mid 2\). That preimage is abelian, so the two commutators are 1, hence \(k_i=k_j\). Three equal nonidentity elements cannot multiply to 1 in an elementary abelian 2-group. The print omits the expansion that puts \(k_ik_j\) in \(H\); the expansion checks.

**Step 5b holds. It is not computationally supported.** Now \(x_1\in DF\) centralizes \(D\cap F\). The element \(x_2r\) lies outside \(DF\) and has order 4 modulo \(F\), so \(k_2=(x_2r)^2\in D\setminus F\). With \(D\cap F\) it generates \(D\), and \(k_2\in Z(K)\), so \(x_1\) centralizes a generating set of \(D\), hence centralizes \(D\). Rotation does the same for every \(x_i\). Then \(c=[x_1,x_2]\) is central of order dividing 2, and \([x_1,x_2r]=ck_1\) is central of order dividing 2. Also \([D,x_2r]=J\). Thus \(M'\) is central of exponent dividing 2, so \(N\) is too, \(r\) centralizes \(D\), \(J=1\), and \(|M'|\le 2\). Each \(h_i=[x_i,a]\) satisfies \(h_i^2=1\) because \(x_i\) centralizes \(D\), and \(k_i=h_ih_i^a=[h_i,a]\in N'\). Again \(k_1k_2k_3=1\) with each factor nonidentity, impossible in a group of order at most 2.

`review_2_split.out` records DF-case pairs \([2,0]\) and \([8,0]\): all ten eligible actions are the \(DF=M\) branch, and the 216 commutator checks never see Step 5b. The review discloses this. Those checks are not evidence for 5b. This audit has none either; 5b rests on the argument above.

**Corollary, correct.** If a witness has abelian \(D\) and a cycling automorphism, the \(\langle\tau\rangle\)-orbit length of \(D\) is divisible by 3. Otherwise some power still cycles \(P/N\) and fixes \(D\). Open: orbit length divisible by 3 (including 6, not only 3), nonabelian \(D\), and no cycling automorphism. Theorem 2 does not forbid abelian \(D\) without a symmetry that equalises the three coset counts.

## 2. Theorem 2 — holds

**Claim.** \(D\) abelian and \(c_j(M)=c_j(N)\), with \(j\ge 1\) least such that \(y_j=i_j(e)>0\). The three nontrivial \(D\)-cosets of \(M\) do not all have the same \(i_j\) count.

**Re-derivation.** Inversion identifies the two generator cosets of \(N/D\), so \(c_k(N)=c_k(D)+y_k+2z_k\). The integer \(z_j\) vanishes: if \(j=1\), elements of \(D\bar a\) have order at least 4; if \(j>1\) and \(x^{2^j}=1\) on that coset, then \(x^2\in De\) and \(y_{j-1}>0\). Equal counts \(x_j\) give \(3x_j=y_j>0\). Lemma 1 applies to \(s=a^2\) and \(n=2^j\), because \(a^4\in D\) so \(s^n\in D\). Abelianness makes the ordered product a homomorphism, so the count is \(0\) or \(|\ker T|\), a 2-power in a 2-group. A positive 2-power is not divisible by 3. Only \(c_j(M)=c_j(N)\) is used. No cycling automorphism and no transport of \(D\) enter. The theorem does not by itself forbid a witness with abelian \(D\).

**Lemma 1, abelianness necessary.** In \(D_8\times C_2\), with the coset of a reflection times the external involution, the count of solutions of \(x^2=1\) is 6. `audit_d8.g`, using the two embeddings of the direct product, prints `coset size 8 square-1 6`. A direct `DirectProductElement` on the original factors is not an element of the product and is not evidence.

**GAP.** `audit_thm.g` scans every Case-2 marking with abelian \(D\) at orders 32 and 64: 400 and 7,232 pairs, matching the review; 304 and 4,688 of them have equal coset counts; none of those has \(c_j(M)=c_j(N)\), and every least-level \(y_j\) is a positive 2-power with \(z_j=0\). This is support, not a proof. Orders above 64 were not scanned.

## 3. Proposition 4, repaired — holds

**Claim.** A cycling automorphism with \(\tau(D)=D\) gives a unique invariant complement \(W_0\) of \(\langle e\rangle\) in \(\Omega\), four complementary \(C_4\)-kernels, \(\tau\) fixing one and cycling three, and the count formulae of the draft. Maschke is not available for an action of order 6.

**Re-derivation of the repair.** The subgroup \(2Q=\langle e\rangle\) is characteristic, so \(\sigma(e)=e\). The quotient \(\Omega/\langle e\rangle\cong P/N\) carries an action of order exactly 3, so \(\bar s^2+\bar s+1=0\). Thus \((s^2+s+1)\Omega\le\langle e\rangle\), and \(s-1\) kills \(\langle e\rangle\). In any characteristic, \((s-1)(s^2+s+1)=s^3-1\); the image of the quadratic lands in the kernel of \(s-1\), so \(s^3=1\) on \(\Omega\). The fixed space of \(s\) is exactly \(\langle e\rangle\), because the quotient action has none. Hence \(W_0=(s-1)\Omega\) maps isomorphically onto the quotient, meets \(\langle e\rangle\) trivially, and is \(s\)-invariant. The other complements are the graphs \(W_f\). Invariance forces \(f\circ s=f\). Since \(s-1\) is invertible on \(W_0\), only \(f=0\) is fixed. The dual of the irreducible order-3 module cycles the other three functionals. Each nonzero functional vanishes on one nonzero vector and is 1 on two, which is the count formula. Each complement misses the cyclic axis, so the quotient is \(C_4\).

If \(D\) is abelian, \(M_0\not\cong N\) by Theorem 2. A moved witness kernel still only has to satisfy \(x_j+2x'_j=y_j=2^g\) with values in \(\{0\}\cup 2^{\mathbb N}\). The pair \((2^g,0)\) works for every \(g\ge 0\), including \(g=0\). The draft's other two displayed solutions need \(g\ge 1\) and \(g\ge 2\). The review's issue 3 is correct. Counting does not kill moved kernels; §1 does, and only under \(M\cong N\).

**GAP.** On \(Q=C_4\times C_2^2\), `audit_thm.g` finds 4 cyclic axes and 64 axis-stable automorphisms inducing order 3 on the Klein quotient: 32 of order 3, 32 of order 6, none other. All 64 restrict to order 3 on \(\Omega\) and fix exactly one of the four complements. This is the whole automorphism group, not a sample.

## What the verifier missed

- Step 1's index-2 bound is not implied by centralizing a subgroup of index 2. It needs \([d^2,f]=[d,f]^2\). The identity holds because \(D\) is abelian; it is not written.
- Step 1 does not treat the line \(\langle w_1\rangle\). The printed spanning sentence covers a shifted line by pairwise sums. The unshifted line needs the product with the coset of \(e\), using \(J\) from the second transport. The claim survives the fill.
- Step 2 writes \(c^{a^2}=c\) immediately after a congruence modulo \(H\). Equality uses \(\exp(H)\mid 2\) and centrality. Both are already proved; the line is missing.
- \(\binom{2^j}{2}\) is even only for \(j\ge 2\). Safe inside the \(j>1\) branch; unsafe if quoted alone.
- In Step 5a, \(k_j\in H\le F_i\) is the symmetric case of "\(k_\ell\in H\)", not the same index. The expansion \(c=k_ih_1\) that puts \(k_ik_j\) in \(H\) is also unwritten. Both check.
- Nothing above is a false conclusion. The review already caught the false three-orbit sentence in Remark 5, the Maschke misuse, the scope of Corollary 3(2), the sampling clock, and the stage-5 near-miss. `audit_orbit.g` reprints the Remark 5 counterexample: order 6, \(D\)-orbit 2, \(G\)-orbit 3, \(M\)-orbit 2, both quotients as required, \(MN=P\). That example does not touch the additional theorem, because the kernels are not isomorphic.

## Not claimed

No witness. Symmetric constructions with abelian \(\tau\)-stable \(D\) are closed, fixed kernel and moved kernel alike. Moving intersections whose orbit length is divisible by 3, nonabelian intersections, and configurations with no cycling automorphism remain open. The order-32/64 scans do not reach the known minimal order \(|P|\ge 1024\).
