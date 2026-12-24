# L6 fullLarge: screen of Lemma S3 (three lines): P/N Klein, B abelian normal, P=NB,
# lines G_v = N<b_v>:  gamma_r(G_3) <= gamma_r(G_1) gamma_r(G_2)  for r = 2..c+1.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Gam:=function(G,r) local K,i; K:=G; for i in [2..r] do K:=CommutatorSubgroup(K,G); od; return K; end;;
st:=[0,0];; t0:=Runtime();;
for n in [32,64,128] do
 for i in [1..NumberSmallGroups(n)] do
  if n=64 and i mod 3<>2 then continue; fi;
  if n=128 and i mod 53<>0 then continue; fi;
  if Runtime()-t0>300000 then break; fi;
  PP:=SmallGroup(n,i);
  if NilpotencyClassOfGroup(PP)<3 then continue; fi;
  nor:=NormalSubgroups(PP);
  for N in Filtered(nor,X->Index(PP,X)=4 and IsElementaryAbelian(PP/X)) do
   c:=NilpotencyClassOfGroup(N);
   for B in Filtered(nor,X->IsAbelian(X) and ClosureGroup(N,X)=PP) do
    hom:=NaturalHomomorphismByNormalSubgroup(PP,N);
    reps:=[];
    for b in B do
     if not b in N and ForAll(reps,x->not x^hom=b^hom) then Add(reps,b); fi;
     if Length(reps)=3 then break; fi;
    od;
    Gs:=List(reps,b->ClosureGroup(N,b));
    for r in [2..c+1] do
     g:=List(Gs,G->Gam(G,r));
     Assert(0,IsSubgroup(ClosureGroup(g[1],g[2]),g[3]));
     st[1]:=st[1]+1;
     if Size(g[1])=Size(g[2]) and Size(g[2])=Size(g[3]) and g[1]<>g[2] then st[2]:=st[2]+1; fi;
    od;
   od;
  od;
 od;
od;
Print("S3 screen [tests, equal-order distinct instances] ",st," time ",Runtime()-t0,"\n");
QUIT;
