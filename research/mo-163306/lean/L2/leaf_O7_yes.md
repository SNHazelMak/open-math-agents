# leaf O7 YES construction log

## Forced shape

Branch: `(r,d)=(1,1)`, `b=2`, common CD characters, `s=1`. H2.7 alternatives 2/3 only.

- `P/D = C4 x C2^2 = <tD> x <xD> x <yD>`, `N = <D, t>`, `M = <D, x, y>`.
- `t^2` is not in `D` (order 4 in `P/D`), while `x^2, y^2` lie in `D` (order 2 in `P/N`). Hence `x^2 = t^2` is impossible.
- Centre pattern: `W = <R, w>`, each line moves `w` to a different central involution of a plane `Z <= R = Omega_1 Z(P)`.
- Class `>= 3` on both kernels needs a noncentral commutator inside each kernel. Three-subgroup: if `[a,x]` and `[b,x]` are central then `[[a,b],x]=1`. So `[a,x]` itself must be noncentral in `M`; `[a,t]` is not an `M`-commutator.
- Equal torsion: `N^ab` gets its `C4` from `t` (`t^2` not in `N'`), `M^ab` must get a `C4` from an element of `M` (`x^2` not in `M'`). The compensating relation is `x^2 = [a,t]` in `N' \ M'`. Rank balance then needs `D/(D cap N')` to have rank one larger than `D/(D cap M')`, because `M` has two generators outside `D` and `N` has one.
- A `G_i`-cycling auto that fixes `N` pointwise forces the three lines to act identically, contradicting faithful `P/N`-action. Any cycling auto must move `N`. On `P/Phi`, `d=4` cannot cycle an order-4 direction with an order-2 direction; a sigma-closed witness wants `d=5` (fixed line + cycled plane).

## Candidate runs

1. `cand_1.g` — `UT(4,Z/4) rtimes C2^2` by diagonal conjugations. `|P|=16384`, class 4, `d=5`, `P^ab=C4 x C2^4`, exp 8. The normal UT copy has `N^ab=C4^3` (`d=3`, fails `d(N)>=4`); some other `C2^2`-kernel passes the proved filters.
   - score **59.2857** (`MNmatch=0.4286`, `Gmatch=0.6667`).
   - Near-miss: split complement. `M` sees two outer involutions, `N` sees a `C4` from the normal copy; no order-3 symmetry, so the three overgroups are not cycled. Invariants that break are abelianization / centre / derived layers of the kernels, not a hard filter. Best cheap pair was `N^ab=C4 x C2^6`, `|N'|=16` against `M^ab=C2^5`, `|M'|=128`.

2. Nonsplit family `x^2=[a,t]`, with `[a,b,x]=z1`, `[a,b,y]=z2`, `[a,x,a]=z3`, `[b,t,b]=z4`. The free class-4 quotient has order `2^16`, `d=5`, all four `z` alive. `Omega_1(Z)` is rank 5 with the four `z` independent, so every central quotient of order 4 kills a `z` (dimension count). Extra relators:
   - `cand_A.g`: `[y,a]=[a,b]`. `|P|=8192`, class 3, `P^ab=C4^2 x C2^3`. `z1=z2=1`, but `z3=[a,x,a]` and `z4=[b,t,b]` survive.
     score **65.7143** (`MNmatch=0.5`, `Gmatch=0.738`). Best admissible pair has identical abelianizations `C4^2 x C2^3`, identical derived subgroup `C2^4`, identical LCS `[2048,16,2,1]`, class 3 both. The split is `|Z(N)|=32` vs `|Z(M)|=16` and `exp(N)=8` vs `exp(M)=4`. The order-8 element is `tb`. Forcing `(tb)^4=1` drops the order to 4096 and kills `z4`.
   - `cand_B.g`: `a^2=t^2`. `|P|=8192`, `z3=z4=1` (the kernel class-3 commutators die; only the line action survives).
   - `cand_F.g` / `cand_2.g`: `x^2=t^2` or quotient by a central `C4`. `|P|=16384`, `z4=1`.
   - Wreath products `D8 wr C2^2`, `Q8 wr C2^2` have elementary `P^ab` (no `C4` quotient). `C8 wr C2^2` and `SmallGroup(64,*) wr C2` have `d(N)=3`.
   - Setting `t^2=[b,t]^2` inside the same family makes `tb` have order 4, but kills `z4` and drops to order 2048.

## Structural lesson

1. `t^2` is not in `D` and `x^2` is in `D`, so the two `C4`s cannot be the same element. Equal torsion needs `x^2=[a,t]` in `N'\M'`.
2. That nonsplit family does close the abelianization gap (`cand_A`: both kernels `C4^2 x C2^3`, `|M'|=|N'|=16`, same LCS).
3. The remaining split is forced by the class-3 commutator in `N`: `b^2=1` and `[b,t,b]≠1` make `[b,t]` order 4, and `tb` has order 8, so `exp(N)=8` while the `C4`-kernel has exponent 4.
4. Killing that order-8 element kills `[b,t,b]` and drops below `|P|>=8192`. Centre sizes differ by the same factor of 2.
5. A `G_i`-cycling auto must move `N`; on `P/Phi` the order-4 direction cannot be cycled with an order-2 direction, so a sigma-closed witness wants `d=5`. `cand_A` has `d=5` but no such auto, and `Gmatch` stays about 0.74.

## NO-side lemmas

- **Square separation.** In any Case-2 group, `t^2` is not in `D` while `x^2,y^2` lie in `D`. Hence `x^2=t^2` is impossible, and the `C4` in `N^ab` (from `t`) and a `C4` in `M^ab` (from `x`) are carried by different elements.
- **Involution triple commutator.** If `a^2=1` and `[a,x]^2=1`, collection gives `[a^2,x]=[a,x]^2[a,x,a]=1`, so `[a,x,a]=1`. A class-3 witness cannot use `[a,x,a]` as its noncentral `M`-commutator when both `a` and `[a,x]` are involutions. The same identity with `b^2=1` forces `[b,t,b]=[b,t]^2`, so a nontrivial value makes `[b,t]` have order 4.
- **Order-8 lock.** In the nonsplit shape `x^2=[a,t]`, `b^2=1`, `[b,t,b]≠1`, with `[t,x]=[x,b]=[y,b]=1`, the product `tb` has order 8. Forcing `(tb)^4=1` kills `[b,t,b]` and drops the order from 8192 to 4096, below Aletheia r11 Thm 18. So this shape cannot equalize `exp(M)` and `exp(N)` at a legal order: the class-3 commutator of `N` manufactures an element of order 8 in `N` that does not lie in `M`.
- **Pointwise cycling.** An order-3 auto fixing `N` pointwise and cycling the three lines acts as the same automorphism on `N` for all three lines, so the `C2^2` action is trivial, contradicting r8 Thm 6. Any cycling auto must move `N`.
