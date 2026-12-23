# L5 fullLarge: screen of the J-variant (Lemma Gamma_J) and of Lemma Gamma at order 128 (sample).
# G = N<b>, B abelian normal in G, b in B\N, B0 = normal closure of b, J normal in G with J <= N:
#   [G,_{s}J] = [N,_{s}J] * [B0,_{s}J]   (s = 1..4)
#   gamma_r(G) = gamma_r(N) * [B0,_{r-1}N]
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Gam:=function(G,r) local K,i; K:=G; for i in [2..r] do K:=CommutatorSubgroup(K,G); od; return K; end;;
It:=function(S,N,k) local i; for i in [1..k] do S:=CommutatorSubgroup(S,N); od; return S; end;;
st:=[0,0];; t0:=Runtime();;
for n in [64,128] do
 for i in [1..NumberSmallGroups(n)] do
  if n=64 and i mod 2<>1 then continue; fi;
  if n=128 and i mod 97<>0 then continue; fi;
  if Runtime()-t0>360000 then break; fi;
  G0:=SmallGroup(n,i);
  if NilpotencyClassOfGroup(G0)<3 then continue; fi;
  nor:=NormalSubgroups(G0);
  for N in Filtered(nor,X->Index(G0,X)=2) do
   for B in Filtered(nor,X->IsAbelian(X) and not IsSubgroup(N,X)) do
    b:=First(GeneratorsOfGroup(B),x->not x in N);
    B0:=NormalClosure(G0,Subgroup(G0,[b]));
    for r in [2..5] do
     Assert(0,Gam(G0,r)=ClosureGroup(Gam(N,r),It(B0,N,r-1))); st[1]:=st[1]+1;
    od;
    Js:=Filtered(nor,X->IsSubgroup(N,X) and Size(X)>2 and Size(X)<Size(N));
    Js:=Js{[1..Minimum(4,Length(Js))]};
    for J in Js do
     for s in [1..4] do
      Assert(0,It(G0,J,s)=ClosureGroup(It(N,J,s),It(B0,J,s))); st[2]:=st[2]+1;
     od;
    od;
   od;
  od;
 od;
od;
Print("gammaJ screen [gamma tests, J tests] ",st," time ",Runtime()-t0,"\n");
QUIT;
