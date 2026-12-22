# C4 (reviser) — the five-member \(2\)-group family is *not* fixed: \(\operatorname{Aut}P_m\cong D_8\times C_{2^{m-2}}\times C_2\) and \(|\operatorname{Aut}^2P_m|=64|P_m|\)

Revision of `C4_gen.md` after `C4_ver1.md` (verdict: false). Claims 1 and 2
of the original are kept unchanged (the verifier confirmed them). The false
Claim 3 (\(\operatorname{Aut}P_m\cong P_m\)) is replaced by the exact
structure of \(\operatorname{Aut}P_m\) and the exact order of
\(\operatorname{Aut}^2P_m\). The cause of the error was that AUTPGRP's
`R.group` is the *input* group, not the automorphism group, so the old
scripts compared \(P_m\) with itself. The new proof is algebraic and valid
for every \(m\ge4\); the GAP screen uses the genuine automorphism group
(`AutomorphismGroup`, never `R.group` as a substitute for Aut).

## Claim

For \(m\ge4\) put \(n=2^m\), \(q=n/4=2^{m-2}\), and
\[
 P_m=\langle a,b,t\mid a^{n}=b^2=t^2=[a,b]=1,\
 t^{-1}at=a^{q+1}b,\ t^{-1}bt=a^{2q}b\rangle
 =A_m\rtimes\langle t\rangle,\quad A_m=\langle a\rangle\times\langle b\rangle\cong C_n\times C_2 .
\tag{C4.1}
\]
Then:

1. \(|P_m|=2^{m+2}\), \(d(P_m)=2\), \(\operatorname{cl}(P_m)=3\),
   \(P_m'=\langle c\rangle\cong C_4\) with \(c=a^qb\), and
   \(Z(P_m)=\langle a^2b\rangle\cong C_{2^{m-1}}\).
2. \(\operatorname{Aut}(P_m)\) is a \(2\)-group with
   \(|\operatorname{Aut}(P_m)|=|P_m|\).
3. \(\operatorname{Aut}(P_m)\cong D_8\times C_{q}\times C_2\). In
   particular \(\operatorname{Aut}(P_m)\) has class \(2\), rank \(4\),
   derived subgroup of order \(2\) and centre
   \(C_2\times C_2\times C_q\); hence
   \(\operatorname{Aut}(P_m)\not\cong P_m\) (so \(P_m\) satisfies the
   `IsEmpty (MulAut G ≃* G)` half of the Lean target).
4. \(\operatorname{Aut}^2(P_m)\) is a \(2\)-group of order
   \(1024q=2^{m+8}=64\,|P_m|\). Hence
   \(\operatorname{Aut}^2(P_m)\not\cong P_m\) and
   \(\operatorname{Aut}^2(P_m)\not\cong\operatorname{Aut}(P_m)\): the
   tower of \(P_m\) returns neither at step \(1\) nor at step \(2\).

The cases \(4\le m\le8\) (orders \(64,128,256,512,1024\)) are additionally
verified by exact GAP computation; in particular the order-\(512\) and
order-\(1024\) members have second automorphism groups of orders \(32768\)
and \(65536\). Nothing is claimed about \(\operatorname{Aut}^k(P_m)\) for
\(k\ge3\) (exploratory data are recorded below but are not part of the
claim).

## Proof

Write \(\theta\) for conjugation by \(t\) on \(A=A_m\), i.e.
\(\theta(x)=t^{-1}xt\), and put \(z=a^{2q}\). Note \(q\ge4\) is divisible
by \(4\), \(n=4q\) divides \(q^2\), and \(q/2+1\) is odd.

**\(\theta\) is an involutive automorphism.** The image of \(b\) has order
\(2\), and \(a^{q+1}b\) has order \(n\) since \(q+1\) is odd; the images
commute. Moreover
\(\theta^2(a)=(a^{q+1}b)^{q+1}a^{2q}b=a^{(q+1)^2+2q}b^{q+2}=a\) and
\(\theta^2(b)=(a^{q+1}b)^{2q}a^{2q}b=a^{2q(q+1)+2q}b=b\), using
\(n\mid q^2\) and \(n\mid 4q\). So (C4.1) is a semidirect product of order
\(2|A|=2^{m+2}\). In general
\[
 \theta(a^ib^e)=a^{i(q+1)+2qe}b^{i+e}.\tag{1}
\]

**Claim 1.** In the abelianization \(b=a^{-q}\) and then \(a^{2q}=1\), so
\(P_m^{\rm ab}\cong C_{2^{m-1}}\times C_2\) and \(d(P_m)=2\) by Burnside's
basis theorem. With \(c=a^qb\) we have \(\theta(a)=ac\), so
\(c=[a,t]\in P_m'\); \(c^2=z\ne1\), \(c^4=1\), and by (1)
\(\theta(c)=a^{q(q+1)+2q}b^{q+1}=a^{3q}b=c^{-1}\) (as \(n\mid q^2\), \(q\)
even). Thus \(\langle c\rangle\) is normal with abelian quotient, so
\(P_m'=\langle c\rangle\cong C_4\), \(\gamma_3=\langle[c,t]\rangle=\langle
c^{-2}\rangle=\langle z\rangle\), and \(\gamma_4=1\) since \(z\) is
central; hence \(\operatorname{cl}(P_m)=3\). By (1), \(a^ib^e\) is fixed by
\(\theta\) iff \(i\) is even and \(qi+2qe\equiv0\pmod{4q}\), i.e.
\(i+2e\equiv0\pmod 4\); this is \(\langle a^2b\rangle\cong C_{2^{m-1}}\).
Elements outside \(A\) act on \(A\) as \(\theta\ne1\), so
\(Z(P_m)=\langle a^2b\rangle\).

**\(A\) is characteristic.** Every element \(xt\) (\(x\in A\)) acts on the
abelian \(A\) as \(\theta\), which inverts \(c\ne c^{-1}\). Hence
\(C_{P_m}(P_m')=A\), a characteristic subgroup.

**Involutions outside \(A\).** For \(x=a^jb^f\), \((xt)^2=x\,\theta(x)=
a^{j(q+2)+2qf}b^{j}\) by (1). This is \(1\) iff \(j=2j'\) is even and
\(2j'(q+2)+2qf\equiv0\pmod{4q}\), i.e. \(j'(q/2+1)\equiv-(q/2)f\pmod q\).
Since \(q/2+1\) is odd, \(j'\) is unique mod \(q\), giving two values of
\(j'\bmod 2q\) for each \(f\): exactly four involutions outside \(A\).
They are \(c^kt\) (\(k\bmod4\)), because \((c^kt)^2=c^k\theta(c^k)=1\).

**Claim 2.** An automorphism \(\alpha\) is determined by \(\alpha(a)\) and
\(\alpha(t)\), since \(b=a^{-(q+1)}t^{-1}at\). As \(A\) is
characteristic, \(\alpha(a)\in A\) has order \(n\), i.e.
\(\alpha(a)=a^ib^e\) with \(i\) odd (\(n\) choices), and \(\alpha(t)\) is
one of the four involutions \(c^kt\). So
\(|\operatorname{Aut}P_m|\le4n=|P_m|\). Conversely define
\[
 \lambda:(a,b,t)\mapsto(a,b,ct),\qquad
 h_{i,e}:(a,b,t)\mapsto(a^ib^e,\ z^eb,\ t)\quad(i\text{ odd},\ e\in\{0,1\}).
\]
\(\lambda\) is conjugation by \(a\) (indeed \(a^{-1}ta=t\,\theta(a)^{-1}a=
tc^{-1}=ct\)). For \(h_{i,e}\), put \(x=a^ib^e\), \(y=z^eb\): then
\(x^n=y^2=[x,y]=1\); \(\theta(x)=a^{i(q+1)+2qe}b^{i+e}=x^{q+1}y\) because
\(i\) is odd; and \(\theta(y)=z^ea^{2q}b=x^{2q}y\) because
\(x^{2q}=a^{2qi}=z\). So \(h_{i,e}\) is an endomorphism, surjective since
\(z\), then \(b\), then \(a\) lie in its image. The automorphisms
\(\lambda^kh_{i,e}\) send \((a,t)\mapsto(a^ib^e,c^kt)\), so they are \(4n\)
distinct automorphisms. Hence
\(\operatorname{Aut}P_m=\{\lambda^kh_{i,e}\}\) has order \(4n=|P_m|\),
a \(2\)-group.

**Claim 3.** \(K=\{h_{i,e}\}\) is a subgroup of order \(n\) with
\(h_{i,e}h_{j,f}=h_{ij+2qef,\,e+f}\) (compute
\(h_{i,e}(a^jb^f)=a^{ij}b^{ej}z^{ef}b^f\), \(j\) odd), so \(K\) is
abelian; \(\langle\lambda\rangle\cong C_4\) meets \(K\) trivially. Since
\(h_{i,e}(c)=a^{iq}z^eb=a^{q(i+2e)}b=c^{i+2e}\) and \(\lambda\) is the
identity on \(A\),
\[
 h_{i,e}\lambda h_{i,e}^{-1}=\lambda^{\,i+2e}.
\]
Let \(s=h_{-1,0}\) (an involution inverting \(\lambda\)),
\(u=h_{5,0}\) and \(v=h_{q-1,1}\). The kernel
\(B=\{h_{i,e}:i+2e\equiv1\pmod4\}\) of the sign map has index \(2\) in
\(K\) and contains \(u,v\). The order of \(u\) is the multiplicative order
of \(5\) modulo \(2^m\), namely \(2^{m-2}=q\); \(v^2=h_{(q-1)^2+2q,0}=
h_{q^2+1,0}=1\). As \(v\notin\langle u\rangle\) (second parameter),
\(B=\langle u\rangle\times\langle v\rangle\cong C_q\times C_2\). Because
\(K\) is abelian and \(s\notin B\), \(K=B\times\langle s\rangle\), and
\(B\) centralizes \(\lambda\). Hence
\[
 \operatorname{Aut}P_m=\langle\lambda,s\rangle\times B\cong D_8\times C_q\times C_2 .
\]
This group has class \(2\), derived subgroup \(\langle\lambda^2\rangle\)
of order \(2\), centre \(Z(D_8)\times B\cong C_2\times C_2\times C_q\),
and rank \(2+2=4\). As \(\operatorname{cl}(P_m)=3\) (or
\(|P_m'|=4\)), \(\operatorname{Aut}P_m\not\cong P_m\).

**Claim 4.** \(D_8\) is directly indecomposable and nonabelian, while every
direct factor of \(B\) is abelian, so \(D_8\) and \(B\) have no common
nontrivial direct factor. By Bidwell–Curran–McCaughan (*Automorphisms of
direct products of finite groups*, Arch. Math. 86 (2006) 481–489),
\[
 |\operatorname{Aut}(D_8\times B)|=|\operatorname{Aut}D_8|\,|\operatorname{Aut}B|\,
 |\operatorname{Hom}(D_8,Z(B))|\,|\operatorname{Hom}(B,Z(D_8))|
 =8\cdot2q\cdot16\cdot4=1024q .
\]
Here \(|\operatorname{Aut}(C_q\times C_2)|=(q/2)\cdot2\cdot2=2q\) (an
automorphism of \(C_q\), a homomorphism \(C_2\to C_q\), and a homomorphism
\(C_q\to C_2\); the \(C_2\to C_2\) block is forced),
\(\operatorname{Hom}(D_8,B)=\operatorname{Hom}(C_2^2,C_q\times C_2)\) has
order \(16\), and \(\operatorname{Hom}(C_q\times C_2,C_2)\) has order \(4\).
Thus \(|\operatorname{Aut}^2P_m|=1024q=2^{m+8}=64|P_m|\), a power of \(2\),
so \(\operatorname{Aut}^2P_m\) is a \(2\)-group not isomorphic to
\(P_m\) or to \(\operatorname{Aut}P_m\). \(\square\)

## Computational checks

GAP 4.16.1, `-q -b -o 8g`, wrapped in `timeout -s KILL 900`. Scripts are
self-contained; the group is built from the relators (C4.1) via a free
group, not from the old semidirect routine.

`C4_screen.g` / `C4_screen.out` (\(m=4,\dots,8\)): checks Claim 1
(order, rank, class, centre \(=\langle a^2b\rangle\), \(P'=\langle
c\rangle\), \(C(P')=A\)); constructs \(\lambda,s,u,v\) explicitly, checks
they are automorphisms of orders \(4,2,q,2\) satisfying the defining
relations of \(D_8\times C_q\times C_2\) (\(s\lambda s^{-1}=\lambda^{-1}\),
\(u,v\) central), that they lie in and generate the genuine
`AutomorphismGroup(P_m)` of order \(|P_m|=16q\) (so this group is a
quotient of \(D_8\times C_q\times C_2\) of the same order, hence
isomorphic); checks class \(2\), rank \(4\), \(|H'|=2\),
\(Z(H)\cong[2,2,q]\) for \(H\) the pc image of the actual automorphism
group; and \(|\operatorname{Aut}H|=1024q=64|P_m|\), a power of \(2\)
(with `R2.group` checked to be the input \(H\)). Output:

```text
m=4 |P|=64 cl(P)=3 |AutP|=64 cl(AutP)=2 Z(AutP)=[ 2, 2, 4 ] |Aut2P|=4096
m=5 |P|=128 cl(P)=3 |AutP|=128 cl(AutP)=2 Z(AutP)=[ 2, 2, 8 ] |Aut2P|=8192
m=6 |P|=256 cl(P)=3 |AutP|=256 cl(AutP)=2 Z(AutP)=[ 2, 2, 16 ] |Aut2P|=16384
m=7 |P|=512 cl(P)=3 |AutP|=512 cl(AutP)=2 Z(AutP)=[ 2, 2, 32 ] |Aut2P|=32768
m=8 |P|=1024 cl(P)=3 |AutP|=1024 cl(AutP)=2 Z(AutP)=[ 2, 2, 64 ] |Aut2P|=65536
SCREEN PASS
```

`C4_rev_check.g` / `C4_rev_check.out`: (i) for \(m=4,5,6\),
`IdGroup(Aut P_m)` equals `IdGroup(D8 x C_q x C_2)`: \((64,196)\),
\((128,1658)\), \((256,26417)\), agreeing with `C4_ver1.out` and the census;
(ii) for \(m=4,\dots,8\), \(|\operatorname{Aut}(D_8\times C_q\times C_2)|
=1024q\) computed directly, confirming the BCM count; (iii) exploratory,
not claimed: \(|\operatorname{Aut}^3P_m|=3\cdot2^{27},\ 3\cdot2^{36},\
2^{40},\ 2^{41},\ 2^{42}\) for \(m=4,\dots,8\). So the tower keeps growing
far beyond \(|P_m|\) at step 3 as well.

The verifier's `C4_ver1.g` (exhaustive enumeration of generator images,
\(n\times4\) valid pairs) independently confirms
\(|\operatorname{Aut}P_m|=|P_m|\) and the second orders. The original
`C4_check1.g`, `C4_check2.g` are superseded: they used `R.group` (the input
group) in place of the automorphism group.

## Relevance

The family \(\{P_m\}\) meets the necessary conditions known for a
\(2\)-group cycle member (class \(\ge3\), centre of order and exponent
\(\ge4\)) and even the strong screen "\(\operatorname{Aut}P\) is a
\(2\)-group with \(|\operatorname{Aut}P|=|P|\)", and \(P_m\) does satisfy
\(\operatorname{Aut}P_m\not\cong P_m\). But it is not a fixed point (as
`C4_gen.md` wrongly claimed) and not a period-\(2\) witness: the first step
lands on the class-\(2\) group \(D_8\times C_q\times C_2\) of the same
order, and the second step multiplies the order by \(64\). Equal order at
one step therefore says nothing about return; the first-level image is a
"\(D_8\times\)abelian" group whose automorphism tower grows. The family
(including the requested orders \(512\) and \(1024\)) can be removed from
the constructive search for periods \(1\) and \(2\); longer periods are
not formally excluded, although the exact step-3 orders computed above
show no sign of return.
