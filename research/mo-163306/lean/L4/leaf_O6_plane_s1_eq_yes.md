# L4 O6 equal plane: local repair of L3 candidate 10

## Shape

Use $D=M\cap N$, $M/D=C_2^2$, $N/D=C_4$, and the three line preimages
$G_i$. In the minimal equal-weight plane the Chermak–Delgado (CD) tops
$H_M,H_N$ meet in $A=H_D$, the bottoms $C=K_M,B=K_N$ generate $K_D$,
$H_MD=M$, and $[H_M:A]=[H_N:A]=q\ge4$. The image of $H_N$ has order
two or four modulo $D$. The elementary centres of $M,N$ meet at
$R=\Omega_1 Z(P)$ with index two each and together span $\Omega_1 Z(D)$
($s=1$). On $B$ the exterior tops act by $z_i\lambda_i$, with independent
binary forms and $z_3=z_1+z_2$; $K_{G_i}=\ker\lambda_i$. Exclude the
shared-direction conjunction in `Skeleton.lean` (not just its last clause).
An exact witness also needs faithful action on $N^{ab}$, nonidentical
isomorphic derived kernels of order at least 16 and class at least three
for the kernels.

The requested seed is **not itself in this leaf**. Write its generators
as $g_1,g_2,g_3,t,e=t^2,a,u,b_1,b_2,b_3,d,z_1,z_2$ and put
$E=\langle a,u,b_1,b_2,b_3,d,z_1,z_2\rangle$.
The marking has $M=E\langle g_1,g_2e,g_3\rangle$,
$N=E\langle g_1g_2g_3,t\rangle$. On the seed GAP gives
$H_M=E\langle g_3\rangle$, $H_N=E\langle e\rangle$, $A=E$:
this is a line with $q=2$. Counting roots including 1 gives
$(M,N;G_1,G_2,G_3)=(128,192;192,192,384)$ and $(C,B)=(32,64)$.
I therefore separate local root repairs from attempts to move the
action onto the actual plane.
