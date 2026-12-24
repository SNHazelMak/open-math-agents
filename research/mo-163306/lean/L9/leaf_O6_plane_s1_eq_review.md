# L9 review — `leaf_O6_plane_s1_eq`

**Verdict: `major`.** E2b-II-small is proved. The claimed closure of elementary E4b-2 is not: the last inference puts the detector element in \(B\), but \(C_E(t)\) properly contains \(B\). The order \(2^{23}\) is not proved. Leave `Skeleton.lean` unchanged. The whole Lean leaf stays open.

## Mechanical screen

Reran `L9/o6eq_square.g` in GAP 4.16.1. Exit 0; the script's asserts passed. Counts match §10: square atoms 1024/512 and 6 Klein basis changes; good-colour counts 504, 224, 0 with action size 8; 24 order-1024 root models; restriction survivors by rank 1, 21, 126, 168 on 511 nonzero triples; flag actions 11200 and 1872; codomain ranks 56, 576, 384; 288 rank-four second evaluations; 8 invariant flags in the \(C_4\times C_2\) model; 2 cyclic coatoms and 256 norm checks. The third good-colour counter is 0. These are local models. They do not exercise the two-lift gluing.

## Scope and citations

`leaf_O6_plane_s1_eq` is still `sorry`. The six L7 cells are E4b-2, E4c-nc, E2b-II-small, E2b-II-large, E2d-I, E2d-II. Shared means \(I\le B_i\). Case 2, minimum-witness descent (round 2 Lemma 10), and the c4 CD calculus are the allowed CONTEXT inputs. The leaf-specific reductions are the reviewed L6 §§1–2, 5.1–5.2, 6 and L7 §§1–3, including \(C_C(x)=I\), both \(N\)-atom colours in \(R\), and \(J_{G_i}=J_N\langle z_i\rangle\). No prohibited CONTEXT item is used. In particular §5 proves its square identities; it does not cite raw lift-independent squares, and Lemma FF is not used.

The absence test, as stated in O8 §5 and repeated in the draft before §4.2, concludes that commutators vanish. Membership in a centre is a further step.

## What is proved

**§2 closes E2b-II-small.** The L7 repairs apply. \(J_N\cap Z=1\) is the L6 argument. Any \(f:M\to N\) sends the preimage of \(yH\) to \(xH_M\), because \(y\) and \(xy\) move \(I\) by \(z_3\in J_M\) while \([B,y]=Z\) misses \(J_N\). Thus \(f(I)=C_B(y)=UW\) and \(f(\langle z_3\rangle)=\langle\delta\rangle\), so \(\delta\in J_N\setminus Z\) and \(\delta\) is not a colour in \(N\). The odd-square test then forces that colour: if \(t\) moves \(V=[C,x]\), the second \(N\) label is \(\langle\delta\rangle\); if not, \(\omega=1\) puts \(z_3\) in \(V\), and \(\omega=0\) gives \([C,t]\le U\) and an optimal atom \(A\langle t^2\rangle\) of colour \(\delta\). Both contradict the previous sentence.

**§3, the detector, is proved without elementary \(E\).** If \(q_0\in B-IW\) and \([q_0,D]\le\langle c\rangle\), then \(T_N=F_*\langle c\rangle\) with \(c\notin F_*\), or else \(T_N=T_M\). Detection is intrinsic. Here \(c\) is detected in \(N\). A colour detected in \(M\) lies in \(F_*\) and is detected in \(N\); otherwise \(J_MT_M\le J_NT_N\). No element of \(I\) has commutator exactly \(\langle z_1\rangle\), so \(z_1\) is undetected. Half-count one therefore contributes one more detected colour in \(N\) than in \(M\).

**§5, up through \(\ell\ge8\), is proved for non-elementary \(E\).** The square calculation is internal to abelian \(E=Z(A)\). Equal orders give \([E^2:I^2]=4\), descent gives \(\Omega_1(I)=R\) and \(E^2\le R\), and \(q=4\) gives \(|I:R|=|I^2|\ge\ell\) and \(|R|\ge4\ell\). The \(\ell=4\) adjustment kills both nonshared characters and lands in \(B-IW\) with commutator \(\langle c\rangle\), contradicting §3. Also \(q_0\notin E\): otherwise \(q_0\in kC\cap\Omega_1(E)\) and that intersection is empty, since \(WC\cap B=IW\).

**§6 is proved.** The nonshared lifts are independent modulo \(L=C_P(I)\), and \(16\ell\ge 2^{r+\epsilon}q^2\). Saturation gives the stated elementary sections \(I/R\) or \(I/U\). The one-shared row \(q=4\), \(\ell=8\), all even, is saturated; \(T_N\le R\) and \(t^2\in H\) follow the same commutator chase as the accepted L7 repair for E2b-II-large, without a bound on \(|R|\).

**§§7.2–7.3 exclude the pure triangle at \(q=\ell=8\), all even.** The new \(N\) colours are central and \(J_N\cap Z=1\). The flag and equivariance argument puts \(\delta\in\Pi\) and forces \(|T_N|=16\). The singleton test passes for the \(M\) triple, hence for the \(N\) triple. After transport the only rank-one evaluations are \(p\) and \(k\), with outputs \(\pi\) and \(a\notin\Pi\). No atom has colour \(b\) and counts \((0,1,0)\). The mixed triple needs an old colour, so abelian \(A\) is impossible on this row. This does not close E2d-II.

**§8 excludes the stated alternatives on the one-odd row, and §9 excludes elementary \(E\) in the pure full-projection case.** The identities \([d,t^2]=[i,t]\) and \(\langle\rho\rangle=[C,t^2]\le I^2\langle\delta\rangle\) check. The clause \(\rho\delta=b\) is superfluous: \(\rho\ne\delta\), so \(I^2\) contains \(\rho\) or \(\rho\delta\), and either way \(I^2\ne1\).

## The elementary closure fails

§4.1–4.2 and the gluing through \(q_0\in E\) transfer the O8 template. In particular \(q_0=[p,b_j]\in A\), the absence test gives \([q_0,A]=1\), and \(E=Z(A)\), so \(q_0\in E\) is the right reading of that sentence. The histogram comparisons \(j_M(z_1)=j_D(c)\) and \(j_M(c)=j_N(\delta)\le3\) also reconstruct.

The punchline does not. After \(q_0\in E\) the draft says the commutator with \(t\) is trivial, hence \(q_0\in B\), hence \(q_0\in kI\subset B-IW\), contradicting §3. The jump to \(B\) requires \(C_E(t)=B\).

That is false in this cell. Here \(t\in H=C_P(B)\), \(E\) is elementary abelian, and \(E/B\cong C_2^2\). The action factors through \(H/A\cong C_4\). But \(\mathrm{Aut}(C_2^2)\cong S_3\) has exponent 2, so \(t^2\) centralizes \(E/B\) and \(t\) fixes a line of \(E/B\). Thus \(C_E(t)\) has index at most 2, not 4. An element of \(E\) fixed by \(t\) need not lie in \(B\), and the detector is not reached.

L6 §5's sentence "\([E,t]\) has order four since \(C_E(t)=B\)" is the same false assertion. It cannot be cited to repair the jump. The GAP screen does not cover this gluing, so it does not fill the gap.

## The \(2^{23}\) bound is not proved

For non-elementary \(E\), non-movement under \(A\) would repeat the gluing with \(A\)-conjugates and again give \(q_0\in E\), contradicting \(q_0\notin E\). That half does not use the broken jump, so the internal \(c\)-class does move under \(A\).

The size bound does not follow. "Another colour below \(K_0\), \(c\) twice internally, even counts, so \([A:E]\ge16\)" gives no chain of length 4. Even counts of 2 fit in index 4 or 8. The displayed product uses that unproved factor. Do not adopt \(|P|\ge2^{23}\).

The proved inputs do give a weaker bound: \(|R|\ge4\ell\), so \(|E|\ge16\ell|R|\ge64\ell^2\), and nonabelian \(A\) gives \([A:E]\ge4\). Hence \(|P|\ge4096\ell^3\). At \(\ell\ge8\) this is at least \(2^{21}\), which is stronger than the L7 bound \(2^{18}\) but is not the claim in the draft.

## Disposition

| L7 cell | After this review |
|---|---|
| E4b-2 | **Open**, including elementary \(E\). Detector stands. Non-elementary: \(\ell\ge8\) and the internal \(c\)-class moves under \(A\). Do not adopt \(2^{23}\). |
| E4c-nc | **Open**, with §6. At \(q=8\), \(r=0\), pure case has \(I^2\ne1\); mixed abelian elementary \(E\) is out (§9). |
| E2b-II-small | **Closed** (§2). |
| E2b-II-large | **Open**, with the §6 saturation restrictions, including \(T_N\le R\) and \(t^2\in H\) for one shared direction at \(q=4\), \(\ell=8\). |
| E2d-I | **Open**, with §6. At \(q=\ell=8\), \(r=1\), the §8 exclusions stand: not \(c\notin Z\) with the three upper \(N\) colours distinct in \(R\) and \(J_N\cap Z=1\); for abelian \(A\), not \(c\notin Z\). |
| E2d-II | **Open**. At \(q=\ell=8\), the pure triangle is impossible and the mixed triple needs nonabelian \(A\). |

One L7 cell closes. Five remain open, and elementary E4b-2 is not a closed sub-branch. No Lean change.
