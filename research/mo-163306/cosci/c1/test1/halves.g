SizeScreen([4000,24]);;
Read("evolve/evaluate.g");;
H4Halves:=function(n,ids)
 local P,i,A,B,M,N,MM,T,t,L,R,r,G,key,left,right,Q,m,X,c,d,l,g,u,v,m0,n0,ms;
 left:=[]; right:=[];
 for i in ids do
  P:=SmallGroup(n,i); A:=AbelianInvariants(P);
  if Length(A)<3 or Maximum(A)<4 or IsAbelian(P) then continue;fi;
  MM:=EvKernelsToC4(P); T:=EvTriples(P);
  ms:=Filtered([1..Length(MM)],j->IsAbelian(MM[j]));
  for t in T[2] do
   N:=t[1]; G:=T[1]{t[2]}; r:=Size(DerivedSubgroup(N));
   if r=1 then
    if Length(Set(G,AbelianInvariants))>1 then continue;fi;
    for m in [1..Length(MM)] do
     M:=MM[m]; c:=Size(DerivedSubgroup(M));
     if not (c in [2,4]) or Size(ClosureGroup(M,N))<>n then continue;fi;
     X:=DerivedSubgroup(M);
     key:=[c,AbelianInvariants(N),AbelianInvariants(M),AbelianInvariants(N/X),IdGroup(P/X)[2]];
     Add(right,[key,i,m,t[2]]);
    od;
   elif r in [2,4] then
    for m in ms do
     M:=MM[m];if Size(ClosureGroup(M,N))<>n then continue;fi;
     X:=DerivedSubgroup(N);
     key:=[r,AbelianInvariants(M),AbelianInvariants(M/X),AbelianInvariants(N),IdGroup(P/X)[2]];
     Add(left,[key,i,m,t[2]]);
    od;
   fi;
  od;
 od;
 return [left,right];
end;;
PairSummary4:=function(Y)
 local k,keys,L,R,common,r,il,ir;
 L:=Y[1];R:=Y[2];keys:=Intersection(Set(L,x->x[1]),Set(R,x->x[1]));
 for r in [2,4] do
  common:=Filtered(keys,x->x[1]=r);
  il:=Filtered(L,x->x[1] in common);ir:=Filtered(R,x->x[1] in common);
  Print("r=",r," raw ",Number(L,x->x[1][1]=r)," ",Number(R,x->x[1][1]=r)," matched ",Length(il)," ",Length(ir)," distinct IDs ",Length(Set(il,x->x[2]))," ",Length(Set(ir,x->x[2]))," keys ",Length(common),"\n");
  for k in common do
   Print(k," ",Number(il,x->x[1]=k)," ",Number(ir,x->x[1]=k),"\n");
  od;
 od;
end;;
if not IsBound(OnlyHalves) then
 for ord4 in [64,128] do
  Print("order ",ord4,"\n");
  Y4:=H4Halves(ord4,[1..NumberSmallGroups(ord4)]);
  PairSummary4(Y4);
  PrintTo(Concatenation("cosci/c1/test1/halves",String(ord4),".dat"),"Y4:=",Y4,";;\n");
 od;
fi;
