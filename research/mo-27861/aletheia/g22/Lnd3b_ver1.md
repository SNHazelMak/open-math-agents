# Lnd3b — verifier report 1 (independent)

**Verdict: correct.** Minor presentational points only (findings 6–9). No fatal or serious gaps.

## What was checked

I re-derived every step of `Lnd3b_gen.md` by hand. I also wrote an independent GAP implementation, which does not use the author's `U2_lib.g` or `LBTest`:

- `Lnd3b_v1lib.g`: successor $T_Q(P)$ is built as the fibre product of $Q$ and the stabiliser of $N$ in $\operatorname{Aut}P$ over $\operatorname{Inn}Q$. There is a size sanity check $|T|=|Q||R(P)|$. $m_p$ is computed by enumerating all kernel subgroup classes.
- Drivers: `Lnd3b_v1{a,b,c,d}.g`, `Lnd3b_v2{a,b,c}.g`, and `Lnd3b_v1prof.g` (timing only).

The drivers test inequality (1), $|V|m_p(\pi^+)\ge|V|^d m_p(\pi)$, for **every** cover $P\to P/N$ with $1<N<P$ and every prime $p$ dividing $|N|$. This includes $d=0,1$, where (1) is also asserted. Each time the successor kernel had order at most 64 (32 for order 64), $m_p(\pi^+)$ was computed independently. The drivers also test strictness $m_p(\pi^+)>m_p(\pi)$ whenever $d\ge2$ and $V\ne1$.

Coverage, before the 900 s kills on a heavily shared machine:

| Run | Coverage | Strict cases ($d\ge2$, $V\ne1$) |
|---|---|---|
| `Lnd3b_v2a` | all groups of orders 16, 24, 27 (398 covers) | 131, including non-nilpotent order-24 covers |
| `Lnd3b_v1a` | orders 8 and 12 with a second iteration $T_Q(T_Q(P))$ (59 + 49 covers) | — |
| `Lnd3b_v1b`, `Lnd3b_v2b` | 32#1–30 | — |
| `Lnd3b_v1c` | 48#1–25 | — |
| `Lnd3b_v1d` | 64#1–100 (1085 covers) | — |
| `Lnd3b_v2c` | 54 and 81#1–15 | — |

**Zero violations** of (1) or of strictness. Equality in (1) occurs often (`eqBound` counts), so the bound is sharp. The screen's mutant, with $d+1$ in place of $d$, is false, and this is consistent with those equality cases.

## Findings

1. **(OK) Shears.** For $u\in\operatorname{Hom}(Q,V)$, $\tau_u$ is an automorphism with $\pi\tau_u=\pi$. The map $u\mapsto(1,\tau_u)$ is an injective homomorphism into $\ker\pi^+$. $|\operatorname{Hom}(Q,V)|=|V|^d$ because $\operatorname{Hom}(Q,C_p^k)=\operatorname{Hom}(Q,C_p)^k$. $S$ centralises $\Delta(P)$, since $\tau_uc_x\tau_u^{-1}=c_{x\,u(\pi x)}=c_x$ with $u(\pi x)$ central. The group law in $P^+$ is componentwise with left composition, so the conjugation computation is correct.

2. **(OK) Key step (2).** $\Delta(e)=(1,c_e)$. If $c_e=\tau_u$, then for $h\in H=C_P(E)$ we get $h=ehe^{-1}=h\,u(\pi h)$. Since $\pi(H)=Q$, $u=1$. This is exactly where admissibility is used, and it is sound.

3. **(OK) Admissibility propagates.** $E^+=\Delta(E)S$ is the commuting product of two groups of exponent $p$ with trivial intersection, so it is elementary abelian, and it lies in $\ker\pi^+$. $\Delta(H)$ centralises $\Delta(E)$, because $[H,E]=1$, and it centralises $S$ by finding 1. Also $\pi^+\Delta(H)=\pi(H)=Q$. Finally $\ker\Delta\cap E=E\cap Z(P)\subseteq V$, since $E$ has exponent $p$. So (3) holds, and $m_p(\pi^+)\ge m_p(\pi)|V|^d/|E\cap V|\ge m_p(\pi)|V|^{d-1}$, which gives (1). $m_p\ge1$ is always defined, since $E=1$ is admissible.

4. **(OK) Periodicity and the $p$-group corollary.** $m_p$ is invariant under isomorphism over $Q$, even up to a base automorphism, and $d$ is fixed along the orbit. With $d\ge2$, $m_p$ is nondecreasing around the cycle and strictly increases at any edge with $V\ne1$, so $V=1$ at every level. For $p$-groups, $1\ne N\trianglelefteq P$ forces $N\cap Z(P)\ne1$, so $N=1$. The successor of the identity cover is $\{(q,c_q)\}\cong Q$. So every NDL, constant or not, is excluded. Note that the theorem does not need intermediate covers to be $p$-groups.

5. **(OK) Global step §4.** The inputs are the verified N1f(d) Transfer/Converse, N1f(a4) and N1f(c), as also used by U2(B),(C1):
   - $G\cong K\times_QP_0$ with $K$ centreless and every $P_i$ nilpotent;
   - $P_{i+1}\cong T_Q(P_i)$ over $Q$;
   - $T_Q^{nm}(P_0)\cong P_0$ over $Q$.

   The argument then runs as follows:
   - **Noncyclic primes.** At each prime with $Q_p$ noncyclic, $d_p(Q)=d_p(Q_p)\ge2$ by the Burnside basis theorem. $N_{i,p}\trianglelefteq P_{i,p}$ and $Z(P_{i,p})\le Z(P_i)$, so finding 4 gives $N_{i,p}=1$.
   - **Cyclic primes.** At primes with $Q_p$ cyclic, $T_{Q_p}(X)=Q_p\times R(X)$ literally.
   - **Directness.** So every successor is direct over $Q$, and $P_0$ is a successor.
   - **Completeness of $K$.** Then $\Lambda(P_0)=\operatorname{Aut}Q$, and N1f(c) gives $\operatorname{Aut}K=\operatorname{Inn}K$, so $K$ is complete.
   - **Contradiction.** $K\times_Q(Q\times M)\cong K\times M$ with $M=\ker\pi_0$ nilpotent. That is `DirectShape G K M`, which contradicts `hnd`.

   The hypothesis `OnCycle` supplies the nonconstancy needed by N1f(d). I found no circularity: N1f/S1/U2 do not assume L_nondirect.

6. **(Cosmetic, wording of §1.)** The $D_{16}$ example has a class-**three** base. For class-two $Q$, $Q'\le Z(Q)$, so "$s(Z(Q))$ central" implies "$s(Q')$ central", and Lnp2's twisted section is valid there. §1 therefore shows why Lnp2 does not *extend* beyond class two; it does not refute Lnp2. The heading "Where the class-two section fails" should say so explicitly, so that Lnp2 is not read as retracted. I hand-checked the computation itself:
   - $r$ has order 4 on $N$;
   - $brb$ acts as $r^{-1}$;
   - $x^{rbr^{-1}}=xyz\ne xy$.

7. **(Cosmetic, Lean interface.)** In `step`, the hypothesis `hv` supplies a single $v$. The strictness count needs the shears with values in the **whole** $V=\Omega_1(\ker\pi\cap Z(P))$, because $\ker\Delta\cap E=E\cap V$ can exceed $\langle v\rangle$. With $V$ in place of $\langle v\rangle$ the count is $|B|=|E||V|^2/|E\cap V|\ge|E||V|>|E|$. The prose says "arbitrarily in $V$", which is right, but the formaliser must define $V$ as a subgroup inside the proof. Also, §4 in Lean would require formalising the N1f/O5 transfer, which is not in the Skeleton. That is a formalisation cost, not a mathematical gap.

8. **(Cosmetic.)** "A maximum $E$ contains $V$, as $EV$ is still admissible" holds because $V$ is central of exponent $p$, so $EV$ is elementary abelian and $C_P(EV)=C_P(E)$. A one-line justification would help.

9. **(Remark, scope.)** The same argument applied to direct covers $A\times N\to A$ shows something stronger. In that case every elementary abelian $E\le N$ is admissible, and $T_A(A\times N)=A\times F_A(N)$. So there is no periodic $F_A$-orbit with $N\ne1$ a $p$-group whenever $A$ has noncyclic Sylow $p$-subgroup. Hence twisted orbits (L_twist) need the 2-part of $K^{ab}$ to be cyclic. This is consistent with D1(c) and T1, which only give necessary conditions, and it is worth recording. Lnd3b itself makes no claim about cyclic $Q_p$, correctly.
