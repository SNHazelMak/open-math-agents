# S1 — Exact flat-cut sewing and rotation (prover round 1, claudeopus55)

**Verdict: the lemma is true. Status: proved** (formal proof below; no step depends on
computation). A separate script, `check_s1_claudeopus55_r1.py`, with its output in
`check_s1_claudeopus55_r1.out`, checks the two rules on random diagrams. It is a
**numerical** sanity check of the rules as implemented, not part of the proof. No
counterexample file is produced.

## 0. Setting and conventions

Sites are $0,\dots,7$, local dimension $4$, computational basis $\{0,1,2,3\}$.
Let $d(a)=D_{aa}$, with $D=\operatorname{diag}(1,1,-1,-1)$, so $d(a)\in\{\pm1\}$ and
$d(a)^2=1$. For a word $y=(y_0,\dots,y_7)$ and a permutation $\sigma$ of the sites
write $(y\circ\sigma)_s=y_{\sigma(s)}$.

**The literal twist.** $\pi=(0\,4\,2\,6)(1\,3\,7\,5)$, i.e.
$\pi(0)=4,\pi(4)=2,\pi(2)=6,\pi(6)=0$, $\pi(1)=3,\pi(3)=7,\pi(7)=5,\pi(5)=1$.
$P_\pi$ moves the content of site $s$ to site $\pi(s)$, and $T=D_0D_1P_\pi$ applies $D$
at the destination sites $0=\pi(6)$ and $1=\pi(5)$:
$$
(T\psi)(y)=d(y_0)\,d(y_1)\,\psi(y\circ\pi). \tag{0.1}
$$
This is exactly `T_physical` in
`../../l3-certified-53689d8c/C3/c3_common_claudeopus55_r1.py` (lines 40–50: `y[PI[j]] = d[j]`,
sign `DS[y[0]]*DS[y[1]]`), and it agrees with the half-cycle form $T=R\otimes R$,
$R=D_0P_{(0\,1\,2\,3)}$ on the ordered halves $(0,4,2,6)$, $(1,3,7,5)$ of
`../../twisted-44-nogo-96644ba6/plan.md`. Both $D$ and $P_\pi$ are real matrices.

**Hypotheses.** A *C3 state* is a vector $\psi\in(\mathbb C^4)^{\otimes8}$ with

* **(N)** $\|\psi\|=1$;
* **(E)** $T\psi=\mu\psi$ with the literal character $\mu=-i$ (i.e. $\psi\in V=\ker(T+iI)$);
* **(F)** $\rho_C:=\operatorname{Tr}_{C^c}|\psi\rangle\langle\psi|=I/256$ for every
  four-site set $C$ (equivalently for one side of each of the 35 balanced cuts; see 1.1).

The sewing rule uses only (N) and (F); the rotation rule uses only (E) (with any
$\mu$). In particular S1 is a property of every C3 state; it is not claimed to
distinguish C3 states from anything.

**Diagrams** (as in `../plan.md`, "Diagram conventions"). A closed diagram $\Gamma$ has
finitely many ket vertices and equally many bra vertices, each with eight ports labelled
$0,\dots,7$; each ket port is joined to exactly one bra port (any site label) by a
directed edge (wire) carrying a label $e\in\{0,1\}$ (meaning $D^e$); $\Gamma$ may also
contain detached labelled loops. The value $\operatorname{ev}_\psi(\Gamma)$ is obtained by
assigning an index $x\in\{0,..,3\}$ to every ket port and $y$ to every bra port, taking
the product of $\psi(\text{ket port indices})$ over ket vertices (ports in order
$0..7$), $\overline{\psi}(\text{bra port indices})$ over bra vertices, $(D^e)_{y,x}$
over wires (source index $x$, destination index $y$), $\operatorname{tr}(D^e)$ over
detached loops, and summing over all indices. The empty diagram has value $1$.

**Lemma 0 (one index per wire; proved).** Since $(D^e)_{y,x}=\delta_{xy}\,d(x)^e$,
summing out the destination index of each wire gives
$$
\operatorname{ev}_\psi(\Gamma)=\prod_{\text{loops}}\operatorname{tr}(D^{e})
\sum_{a:\,\mathrm{wires}\to\{0,..,3\}}\ \prod_{w}d(a_w)^{e_w}
\prod_{\text{ket }K}\psi\big(a_{w_K(0)},\dots,a_{w_K(7)}\big)
\prod_{\text{bra }B}\overline\psi\big(a_{w_B(0)},\dots,a_{w_B(7)}\big),
\tag{0.2}
$$
where $w_V(s)$ is the wire at port $s$ of vertex $V$. Here $\operatorname{tr}(D^0)=4$,
$\operatorname{tr}(D^1)=1+1-1-1=0$. Consequently the direction of a wire is immaterial
for evaluation (only its two endpoints and its label matter), and labels on a single
index compose as $d(a)^{e}d(a)^{e'}=d(a)^{e+e'\bmod 2}$. $\square$

Each relation below is an identity between values of two diagrams that agree outside one
or two vertices; "in arbitrary larger diagrams" means the identity holds for **every**
choice of the rest of the diagram. All proofs below hold the indices of the untouched
wires fixed and act on a partial sum, so this generality is automatic.

## 1. Sewing (S1.1)

### 1.1 Flat reductions of all sizes $\le4$ (proved)

*Claim.* Under (N),(F): for every site set $S$ with $|S|\le4$,
$\rho_S=I/4^{|S|}$ (with $\rho_\emptyset=1$).

*Proof.* First, (F) for one side of a balanced cut gives it for the other side: let $M$
be the $256\times256$ coefficient matrix with rows indexed by $x_C$ and columns by
$x_{C^c}$. Then $\rho_C=MM^\dagger$ and $\rho_{C^c}=M^{\mathsf T}\overline M=
\overline{M^\dagger M}$. If $MM^\dagger=I/256$ then $16M$ is a square matrix with a right
inverse $16M^\dagger$, hence $M^\dagger M=I/256$, so $\rho_{C^c}=I/256$. Thus all 70
four-sets are flat if one side of each of the 35 cuts is.
Now let $|S|\le4$ and choose a four-set $C\supseteq S$. Partial trace is transitive,
so $\rho_S=\operatorname{Tr}_{C\setminus S}(I_{4^4}/256)=4^{4-|S|}I_{4^{|S|}}/256=
I/4^{|S|}$. For $S=\emptyset$ this reads $\rho_\emptyset=\|\psi\|^2=1$ by (N). $\square$

In indices: for any $S$ with $|S|\le4$ and $R=S^c$,
$$
\sum_{x_R}\psi(x_R,u_S)\,\overline{\psi(x_R,v_S)}=\langle u|\rho_S|v\rangle
=4^{-|S|}\prod_{t\in S}\delta_{u_t v_t}. \tag{1.1}
$$

### 1.2 Statement

Let $K$ be a ket vertex and $B$ a bra vertex of $\Gamma$, and $A$ a site set with
$k=|A|\ge4$, such that for each $s\in A$ there is a wire of label $0$ (identity)
from port $s$ of $K$ to port $s$ of $B$. Form $\Gamma'$ by:

1. deleting $K$, $B$ and the $k$ wires indexed by $A$;
2. for every $t\in A^c$, splicing the wire $w_K(t)$ (attached at port $t$ of $K$) to the
   wire $w_B(t)$ (attached at port $t$ of $B$): the end of $w_K(t)$ at $K$ is glued
   to the end of $w_B(t)$ at $B$;
3. every maximal chain of glued wires becomes one wire whose label is the sum mod 2 of
   the labels in the chain; a chain that closes up becomes a detached loop with that
   summed label. Wires between $K$ and $B$ at ports of $A^c$ (with any labels and any
   site labels, matched or not) are kept and followed in this process.

**Claim (proved).** Under (N),(F), $\Gamma'$ is a closed diagram and
$$
\operatorname{ev}_\psi(\Gamma)=4^{k-8}\,\operatorname{ev}_\psi(\Gamma'). \tag{1.2}
$$
For $k=8$ nothing is spliced and the factor is $1$.

### 1.3 Proof

*Step 1: $\Gamma'$ is a well-formed closed diagram.* Consider the "splice graph" whose
nodes are the wires of $\Gamma$ incident to a port of $K$ or $B$ in $A^c$, with an
edge $\{w_K(t),w_B(t)\}$ for each $t\in A^c$ (a self-loop if $w_K(t)=w_B(t)$, i.e. a
wire from $K{:}t$ to $B{:}t$). Every wire has exactly one ket end and one bra end.
Port $t$ of $K$ is a ket end, port $t$ of $B$ is a bra end, and the ports of $A$ are
occupied by the deleted wires, so each node meets at most two splice edges: its ket end,
if it is at $K$, and its bra end, if it is at $B$. Hence components are paths or
cycles. Along a component each splice glues a **ket** end (at $K$) to a **bra** end
(at $B$), so orientations are consistent, i.e. the component is a directed chain. An open
chain therefore has exactly one free ket end (at a ket vertex $\neq K$) and one free bra
end (at a bra vertex $\neq B$), and becomes a legitimate ket$\to$bra wire. A closed
chain consists only of wires running from $K$ to $B$ and becomes a detached loop. Wires
not incident to $K,B$ are unchanged. The numbers of ket and bra vertices both drop by one.

*Step 2: evaluation.* Use (0.2). Fix the indices of all wires not incident to $K$ or
$B$, and for $t\in A^c$ write $u_t=a_{w_K(t)}$, $v_t=a_{w_B(t)}$ (possibly the same
variable). The identity wires on $A$ have weight $d^0=1$ and their indices $x_A$ appear
only in the factors of $K$ and $B$, at the same ports $s\in A$ in both. Thus the partial
sum over $x_A$ of $\psi(\ldots)\overline\psi(\ldots)$ is
$$
\sum_{x_A}\psi(x_A,u_{A^c})\,\overline{\psi(x_A,v_{A^c})}
=4^{-(8-k)}\prod_{t\in A^c}\delta_{u_t v_t}
$$
by (1.1) with $S=A^c$, $|S|=8-k\le4$. (Site order is irrelevant: both factors list
indices by port label, which is the site label.) Substituting this into (0.2), the
remaining summand is $4^{k-8}$ times the product over the other vertices, the
weights $d(a_w)^{e_w}$ of all surviving wires, and the constraints
$\delta_{a_{w_K(t)},a_{w_B(t)}}$, $t\in A^c$. These constraints are exactly the splice
edges of Step 1. Summing out, all wires in one splice component carry a common index $a$,
with weight $\prod d(a)^{e_w}=d(a)^{\sum e_w\bmod2}$ (Lemma 0). For an open chain this
is the weight of the new wire of $\Gamma'$, whose endpoints are the free ends, so the
remaining vertex factors receive the same index. For a closed chain the index $a$
appears nowhere else; its sum is $\sum_a d(a)^{e}=\operatorname{tr}(D^e)\in\{4,0\}$,
the value of the new loop. Comparing with (0.2) for $\Gamma'$ gives (1.2). $\square$

*Remarks.* (i) $k\ge4$ is used only for $|A^c|\le4$. If $k<4$, the scalar formula is
false in general: an AME state need not have flat marginals on five or more sites, and
indeed cannot have $\rho_{A^c}=I/4^{|A^c|}$ there, since that would make $\rho_{A^c}$ full
rank $4^{|A^c|}>4^{|A|}\ge\operatorname{rank}\rho_{A^c}$. (ii) An extra identity wire $K{:}t\to B{:}t$, $t\notin A$,
becomes an $I$-loop (factor 4), consistent with sewing on $A\cup\{t\}$:
$4^{k-8}\cdot4=4^{(k+1)-8}$. (iii) The rule uses neither (E) nor the twist.

## 2. Rotation (S1.2)

### 2.1 The $r$-th power of $T$ (proved)

For $r\ge0$ and a site $s$ put
$$
e_r(s)=\#\{\,0\le j<r:\ s\in\pi^j(\{0,1\})\,\}\bmod 2 .
$$
**Claim.** For every $\psi$ and $r\ge0$,
$$
(T^r\psi)(y)=\Big(\prod_{s=0}^{7}d(y_s)^{e_r(s)}\Big)\,\psi(y\circ\pi^r). \tag{2.1}
$$
*Proof.* First we show by induction on $r$ the unreduced form
$$
(T^r\psi)(y)=\prod_{j=0}^{r-1}d\big(y_{\pi^j(0)}\big)\,d\big(y_{\pi^j(1)}\big)\;\psi(y\circ\pi^r).
\tag{2.1'}
$$
For $r=0$ both sides are $\psi(y)$ (empty product). Assume (2.1') for $r-1$ and apply
it at the word $z=y\circ\pi$. By (0.1),
$$
(T^r\psi)(y)=d(y_0)d(y_1)\,(T^{r-1}\psi)(z)
=d(y_0)d(y_1)\prod_{j=0}^{r-2}d\big(z_{\pi^j(0)}\big)\,d\big(z_{\pi^j(1)}\big)\;
\psi\big(z\circ\pi^{r-1}\big).
$$
Since $z_{\pi^j(c)}=y_{\pi^{j+1}(c)}$ and $z\circ\pi^{r-1}=y\circ\pi^r$, the right side is
(2.1') for $r$ (the factor $d(y_0)d(y_1)$ is the term $j=0$). The exponent of
$d(y_s)$ is the number of pairs $(j,c)$, $0\le j<r$, $c\in\{0,1\}$, with
$\pi^j(c)=s$. Because $0$ and $1$ lie in different cycles of $\pi$, at most one $c$
works for each $j$, so the exponent is $\#\{j<r: s\in\pi^j(\{0,1\})\}$. Since $d^2=1$,
only its parity $e_r(s)$ matters. $\square$

Checks: $\pi^4=\mathrm{id}$ and $\{\pi^j(0),\pi^j(1)\}_{j=0}^{3}$ partitions the
sites, so $e_4\equiv1$ and $T^4=D^{\otimes8}$; then $T^8=I$ and $e_{r+8}=e_r$. The
table of $e_r$, $0\le r<8$, is printed in the `.out` file.

### 2.2 Statement

Let $V_0$ be a vertex of $\Gamma$ and $0\le r<8$ (any $r\ge0$ works). Form
$\Gamma_r$ by moving, for each $s$, the wire attached at port $s$ of $V_0$ to port
$\pi^{-r}(s)$ of $V_0$ and adding $e_r(s)$ to its label. All eight ports are moved
simultaneously using the old port labels and old wire labels. Since $\pi^{-r}$ is a
bijection, $\Gamma_r$ is a closed diagram.

**Claim (proved).** Under (E),
$$
\operatorname{ev}_\psi(\Gamma_r)=\mu^r\operatorname{ev}_\psi(\Gamma)\ \text{ if $V_0$ is a ket},\qquad
\operatorname{ev}_\psi(\Gamma_r)=\bar\mu^{\,r}\operatorname{ev}_\psi(\Gamma)\ \text{ if $V_0$ is a bra}.
$$
For C3, $\mu^r=(-i)^r$ and $\bar\mu^r=i^r$.

### 2.3 Proof

Use (0.2) termwise for a fixed assignment $a$ of indices to wires. Let
$y_s=a_{w_{V_0}(s)}$ be the index of the wire at old port $s$. In $\Gamma_r$, port $t$ of
$V_0$ carries the wire formerly at port $s=\pi^r(t)$, so the vertex factor of $V_0$
becomes $\psi$ (or $\overline\psi$) evaluated at the word $y'$ with
$y'_t=y_{\pi^r(t)}$, i.e. $y'=y\circ\pi^r$. The wire formerly at port $s$ acquires
the extra weight $d(y_s)^{e_r(s)}$. If that wire's other end is at another vertex, that
vertex and its index are unchanged. No wire has both ends at $V_0$ (wires join a ket
to a bra). All other factors are unchanged. For a ket, the changed part of the summand is
$$
\prod_s d(y_s)^{e_r(s)}\;\psi(y\circ\pi^r)=(T^r\psi)(y)=\mu^r\psi(y)
$$
by (2.1) and (E). For a bra it is
$\prod_s d(y_s)^{e_r(s)}\overline{\psi(y\circ\pi^r)}=\overline{(T^r\psi)(y)}
=\bar\mu^{\,r}\,\overline{\psi(y)}$, because the signs are real. So every summand is
multiplied by the same constant and the claim follows. $\square$

*Remark.* Repeated rotations compose: rotating by $r$ then by $r'$ at the same vertex
equals rotating by $r+r'$, by $T^{r'}T^r=T^{r+r'}$ applied to (2.1). Labels add mod 2,
consistent with $d^2=1$. Rotations of different vertices commute and their phases
multiply.

## 3. Summary of what is established

* **Proved.** For any C3 state (indeed any unit vector with all four-site reductions
  maximally mixed), sewing a ket–bra pair along $k\ge4$ matched identity wires equals
  $4^{k-8}$ times the diagram with the remaining same-site-label ports spliced. Labels
  compose mod 2, and closed splice chains become loops valued $\operatorname{tr}I=4$,
  $\operatorname{tr}D=0$.
* **Proved.** For any $\mu$-eigenvector of the literal $T=D_0D_1P_\pi$ (in particular
  $\mu=-i$), rotating one vertex by $\pi^{-r}$ with the toggles $e_r$ multiplies the
  value by $\mu^r$ (ket) or $\bar\mu^r$ (bra).
* **Numerical (sanity check only).** `check_s1_claudeopus55_r1.py` /
  `check_s1_claudeopus55_r1.out`: with a random unit $\psi\in V$ (residual
  $\|T\psi-\mu\psi\|\approx1.3\times10^{-16}$, and $T^4=D^{\otimes8}$ on it), 320 rotation
  tests on random one- and two-pair diagrams have maximal discrepancy
  $4.6\times10^{-18}$. Base values lie between $4.5\times10^{-6}$ and $7.8\times10^{-3}$.
  The sewing rule, implemented literally (chain following, loops, label sums), is
  tested on a local-unitary-dressed product of four ququart Bell pairs. Its reductions
  are flat exactly on pair-free sets, so all 81 sets $A$ with $|A|\ge4$ and pair-free
  $A^c$ are used. In 162 diagrams with random internal $K$–$B$ wiring (135 loops
  created, 105 diagrams with nonzero value), the maximal discrepancy is
  $1.7\times10^{-18}$. A negative control with non-flat $A^c=\{0,1\}$ fails
  ($8.8\times10^{-4}$), as it should. No AME state is used or claimed.

Scope: S1 is a set of valid evaluation rules. Per `../plan.md` ("A barrier to
dimension-free sewing"), S1 alone cannot exclude C3; any contradiction must also use
dimension-specific input such as S2.
