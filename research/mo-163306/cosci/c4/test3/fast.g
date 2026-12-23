Read("cosci/c4/test3/max.g");;
# Only class >= 3 kernels can have a weight in the requested range.
FastParent3:=function(P,s)
 local a,Ms,t,r,N,W,G,M,w,mids,i,eq;
 s[1]:=s[1]+1;
 a:=AbelianInvariants(P);
 if Length(a)<3 or Maximum(a)<4 or NilpotencyClassOfGroup(P)<3 then return;fi;
 Ms:=Filtered(EvKernelsToC4(P),m->NilpotencyClassOfGroup(m)>=3);
 if IsEmpty(Ms) then return;fi;
 t:=EvTriples(P);mids:=List(Ms,IdGroup);
 for r in t[2] do
  N:=r[1];if NilpotencyClassOfGroup(N)<3 then continue;fi;
  eq:=Positions(mids,IdGroup(N));if IsEmpty(eq) then continue;fi;
  W:=Soc2(N);G:=t[1]{r[2]};
  for i in eq do
   M:=Ms[i];
   if not ForAny(GeneratorsOfGroup(N),x->not x^2 in M) then continue;fi;
   s[2]:=s[2]+1;
   w:=First(GeneratorsOfGroup(W),x->not x in M);
   if w<>fail then Check3(P,M,N,G,w,s);fi;
  od;
 od;
end;;
Parent3:=FastParent3;;
Print("size of 512 ID list ",Length(Ids3),"\n");
Sweep3(512,Ids3{[1501..Length(Ids3)]},420000);
Print(Stats3,"\n");
