# Referee report: H3 (escaping elementary centre)

## Verdict

**Accept.** H3.2–H3.8 give a sound conditional disproof of the escaping-W
branch. H3.1 is a correct separate graded descent criterion. This does not
settle the non-escaping branch.

## Mechanical screen

I reran the author's GAP programs with 540-second timeouts into this folder's
`referee/rerun2_*.out` files. The reruns completed without GAP assertion
failures (the small, tail, 512-slice, maximum-intersection, split, derived,
rank, control, marked and flag jobs). Minor random/enumeration-count drift in
the 512 local samples does not affect the reported 1,500-first-plus-remainder
protocol or any assertion. The reported 256 total is 2,356 compatible
weights; the 512 total, read exactly as instructed (the first 1,500 entries
of `large.out`, then `fast.out`), is 1,136+4,344=5,480.

The five controls, the two `cand_cross`/`cand_stem` markings, `h1weak`, the
five chain controls, and the two axis markings reproduce the stated guards.
The 603-length linear systems and 10,752 three-step systems reproduce their
logs. No file in this test directory defines `Candidate := function()`, so
there was no candidate for `evaluate.ps1`.

`referee/local_h31.g` independently tested the core index-two extension
lemma on 928 compatible class-three cases in all groups of orders 16, 32 and
64; every predicted lower-central equality held.

## Line-by-line mathematical check

### H3.1

The initial $T(N)=T(D)\times\langle w\rangle$ and
$T(M)=T(D)\times\langle z\rangle$ identities follow from quotient images and
the equality of the involution-generated subgroup orders under $M\simeq N$.
The key descent is valid: the transported condition at weights $k,j+1,\dots$
shows that every weight-$k$ commutator involving $z$ lies in
$\gamma_{k+1}$, and cyclic-extension descent yields
$\gamma_j(M)=\gamma_j(H)\gamma_{j+1}(M)$ first and then induction to the
trivial end of the lower-central series. Equal lower-central orders for
isomorphic kernels turn the inclusions into equality. The stated subgroup is
characteristic in all five groups and remains in $D$, so the quotient is a
smaller escaping witness. The “minimum” scope is correctly distinguished
from an arbitrary witness.

### H3.2

The exterior-involution argument is correct. On an off line every exterior
involution lies in $wm_vD$, because an involution in $m_vD$ would contradict
the one exterior involution direction in $T(M)$. This excludes an exterior
centre and gives $B(G_v)=W\cap D=R$ by equal centre orders. The commutator
map $v\mapsto[w,m_v]$ is an injective map into $R$, so the three nonzero
commutators form a plane.

The maximum-elementary-subgroup intersection computation is also sound:
projection rank one gives a maximum subgroup of $D$; projection rank two can
only occur on the $y$ line, where the two adjoined elements produce two
distinct maximum elementary subgroups of $D$ over the same intersection.
Thus $L$ occurs in every maximum subgroup and the common characteristic
value is exactly $L$. The two exterior lifts make the $M$ action on $L$ the
$D$ action. Consequently $B(D)=U$ (this is the only point compressed in the
prose: $B(D)\le I\le L$, and the exterior generators centralize $L$).

### H3.3

The direct product in $P/L$ follows correctly from: centrality of $zL$,
isomorphism of the three quotients by their common characteristic $L$, and
equal elementary-centre orders. Multiplication by $w$ moves the chosen
central involution into $M$ without changing centrality modulo $L$. The
isomorphic kernel quotient provides the required involution outside
$D\mathcal L(N)/\mathcal L(N)$; its lift has square in $wL$ and commutator
with $D$ in $L$.

### H3.4

All Frattini identities follow from the direct product. The functor
$[\mathcal L(X),\Phi(X)]$ has the same nonzero-or-zero value in all five
families, and a nonzero value would descend preserving the escaping $w$.
Hence it is trivial. Then
$\Phi(\Phi(P))=\Phi(\Phi(D))$ is another common characteristic value and
minimality makes it trivial. Thus $\Phi(P)$ is elementary abelian and the
action operators on $L$ commute and square to the identity.

### H3.5

The centralizer indices, the transvection line $\ell$, and the descent
functor $[C_X(\mathcal L(X)),X']$ are correct. In particular the off-line
decomposition $J_M=(J_M\cap G_v)\langle z\rangle$ converts the two kernel
terms into an inclusion, while isomorphism supplies equal orders. This
gives $[C,D']=1$, hence $D'\le B(C)=L$, and therefore $P'\le L$.
The subsequent common-Frattini calculation gives
$\Phi(C_P(L))\le R$, which is used legitimately later to control squares.

### H3.6

The computation of $\Delta_N$, $\Delta_{G_y}$ and the two off-line values is
correct. If $r_y\in\Delta$, the common characteristic descent is immediate.
Otherwise equal counts of the invariant test
$x\mapsto|[x,\Phi(X)\mathcal L(X)]|$ supply an exterior element on every
line. Equality to one binary commutator line then forces the common
$[b,F]$ part into $\Delta$ on both off lines. Consequently each $x_v$
centralizes $F$ and
\([x_v,n,n]=[x_v,n^2]=r_v\). Since \([x_v,n]\in L\), every odd
operator on $L$ contains the three-line commutator plane in its image;
in particular it is not a transvection.

### H3.7

Transporting an action operator through a kernel isomorphism gives a
linear endomorphism $f:Q\to Q$ with image $K_0$ and order-two kernel. The
kernel representative is the transvection used in the proof. The stated
span $S_X$ is an isomorphism invariant; the $M$ restriction either produces
an element of $S$ or the common transvection line. Hence $e\in S$ would give
a nontrivial common descent, so $e\notin S$.

The nilpotent-chain flag is valid: kernels grow by at most one dimension,
$q_1$ is odd, $A_1$ has rank at least two, and $A_m$ is rank one. The
intertwining identity $A_iT=TA_{i+1}$ is exactly the definition of the
kernel isomorphism after restriction to $L$. The proof of (3), especially
the replacement $q_1\gets q_1q_{k+1}$, correctly removes the alternative
second coefficient. No two nearby final-chain lines can coincide, since
cancellation would put $e$ in a rank-one image.

### H3.8

The three commutator identities (4) follow from the usual product identity,
$P'\le L$ elementary abelian, and $n_i^2\in F$ for $i>1$. The descending
flag induction is correct: symmetry puts $b_i$ in $V_i$, the vanishing
diagonal moves it one step lower, and the coefficient argument excludes
every attempted jump of length more than $k$. Thus $A_1b_1$ lies in the
single fixed line $\langle p_1\rangle$. Since the chain was chosen
independently of the three directions $v$, this puts all three nonzero
$r_v$ on one line, contradicting H3.2.

## Claim verdicts

- **H3.1: accept.** Correct minimum-escaping descent criterion.
- **H3.2–H3.3: accept.** Correct common intrinsic $L$ and direct splitting.
- **H3.4–H3.6: accept.** Correct minimum-witness Frattini/derived reductions
  and plane-image obstruction.
- **H3.7–H3.8: accept.** Correct action-endomorphism/flag argument; this is
  the new nontrivial closure of the escaping branch.
- **H3.tests: accept.** The logged coverage and counts are reproduced; the
  report correctly labels all sampled-512 and local-model limitations.
- **H3.limit: trivial_or_known.** The non-escaping branch remains open, as
  the report explicitly states.
