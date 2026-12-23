# L5 fullLarge: screen of Lemma Gamma (uniform lower-central adjoining).
# (a) G = N<b>, N normal, B abelian normal, b in B\N:
#     gamma_r(G) = gamma_r(N) * [B0,_{r-1} N],  B0 = normal closure of b in G.
#     In particular [B0,_{r-1}N] <= gamma_r(N)  =>  gamma_r(G) = gamma_r(N).
# (b) M = D*B, D normal, B abelian normal: gamma_r(M) <= gamma_r(D)*[B,_{r-1}M].
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Gam:=function(G,r) local K,i; K:=G; for i in [2..r] do K:=CommutatorSubgroup(K,G); od; return K; end;;
It:=function(S,N,k) local i; for i in [1..k] do S:=CommutatorSubgroup(S,N); od; return S; end;;
st:=[0,0,0,0];; t0:=Runtime();;
for n in [32,64] do
 for i in [1..NumberSmallGroups(n)] do
  if n=64 and i mod 3<>0 then continue; fi;
  if Runtime()-t0>400000 then break; fi;
  G:=SmallGroup(n,i);
  if NilpotencyClassOfGroup(G)<3 then continue; fi;
  nor:=NormalSubgroups(G);
  abn:=Filtered(nor,IsAbelian);
  for N in Filtered(nor,X->Index(G,X) in [2,4]) do
   for B in abn do
    if IsSubgroup(N,B) then continue; fi;
    # (b) with D := N, M := N*B
    M:=ClosureGroup(N,B);
    for r in [2..5] do
     Assert(0,IsSubgroup(ClosureGroup(Gam(N,r),It(B,M,r-1)),Gam(M,r)));
     st[1]:=st[1]+1;
    od;
    if Index(G,N)<>2 then continue; fi;
    for b in Filtered(GeneratorsOfGroup(B),x->not x in N) do
     B0:=NormalClosure(G,Subgroup(G,[b]));
     for r in [2..5] do
      Y:=It(B0,N,r-1);
      Assert(0,Gam(G,r)=ClosureGroup(Gam(N,r),Y));
      st[2]:=st[2]+1;
      if IsSubgroup(Gam(N,r),Y) then st[3]:=st[3]+1; if Size(Gam(N,r))>1 then st[4]:=st[4]+1; fi; fi;
     od;
    od;
   od;
  od;
 od;
od;
Print("gamma screen [M-side tests, line tests, hypothesis met, nontrivial] ",st," time ",Runtime()-t0,"\n");
QUIT;
