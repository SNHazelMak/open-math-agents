# L6 fullLarge (independent generator): screen of Lemma S0 (class bound for N*B).
# P = N*B, N normal, B abelian normal, c = class(N):
#   gamma_{c+1}(P) = [B,_c N] <= gamma_c(N),  gamma_{c+2}(P) = 1,
#   and for every b in B: [b,_{c-1}N] <= N, [b,_c N] <= gamma_c(N).
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Gam:=function(G,r) local K,i; K:=G; for i in [2..r] do K:=CommutatorSubgroup(K,G); od; return K; end;;
It:=function(S,N,k) local i; for i in [1..k] do S:=CommutatorSubgroup(S,N); od; return S; end;;
st:=[0,0,0];; t0:=Runtime();;
for n in [32,64,128] do
 for i in [1..NumberSmallGroups(n)] do
  if n=64 and i mod 3<>1 then continue; fi;
  if n=128 and i mod 61<>0 then continue; fi;
  if Runtime()-t0>300000 then break; fi;
  P:=SmallGroup(n,i);
  if NilpotencyClassOfGroup(P)<3 then continue; fi;
  nor:=NormalSubgroups(P);
  for N in Filtered(nor,X->Index(P,X) in [2,4] and IsAbelian(P/X)) do
   c:=NilpotencyClassOfGroup(N);
   for B in Filtered(nor,X->IsAbelian(X) and not IsSubgroup(N,X)) do
    G:=ClosureGroup(N,B);
    Assert(0,IsSubgroup(Gam(N,c),Gam(G,c+1)));
    Assert(0,Size(Gam(G,c+2))=1);
    Assert(0,Gam(G,c+1)=It(B,N,c));
    st[1]:=st[1]+1;
    if NilpotencyClassOfGroup(G)=c then st[2]:=st[2]+1; else st[3]:=st[3]+1; fi;
   od;
  od;
 od;
od;
Print("S0 screen [instances, class(NB)=c, class(NB)=c+1] ",st," time ",Runtime()-t0,"\n");
QUIT;
