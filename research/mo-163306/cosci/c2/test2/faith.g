SkipVerify2:=true;;
Read("cosci/c2/test2/verify.g");;
FTest2:=function(P,N,G,Ms,stats)
 local B,F,M,S,Z,D,di,I,J;
 B:=FrattiniSubgroup(N);F:=FrattiniSubgroup(P);
 if Length(Set(G,g->Size(FrattiniSubgroup(g))))<>1 then return;fi;
 if not ForAll(G,g->Inv2(g)>Inv2(N)) then return;fi;
 I:=List(G,g->CommutatorSubgroup(N,g));J:=List(I,x->ClosureGroup(B,x));
 Assert(0,J=List(G,FrattiniSubgroup));
 Assert(0,ClosureGroup(J[1],J[2])=F);
 for M in Ms do
  if Size(FrattiniSubgroup(M))<>Size(B) or ClosureGroup(M,N)<>P then continue;fi;
  stats[2]:=stats[2]+1; D:=Intersection(M,N);
  S:=ClosureGroup(B,CommutatorSubgroup(D,M));
  Assert(0,S=ClosureGroup(B,FrattiniSubgroup(M)) and S<>B);
  di:=List(G,g->ClosureGroup(B,CommutatorSubgroup(D,g)));
  if B in di then
   stats[3]:=stats[3]+1;
   Assert(0,Index(F,B)=2);
  fi;
  if Index(F,B)>2 then
   stats[4]:=stats[4]+1;
   Assert(0,IsSubset(N,Centralizer(P,D)) and not B in di);
   if Size(Intersection(Soc2(N),D))<Size(Soc2(N)) and IdGroup(M)=IdGroup(N) then
    stats[5]:=stats[5]+1;
    Z:=Soc2(Omega(D,2,1));
    Assert(0,not IsSubset(B,Z));
   fi;
  fi;
 od;
end;;
FSweep2:=function(n,ids,cap)
 local st,stats,i,P,a,t,Ms,h;
 stats:=[0,0,0,0,0];st:=Runtime();
 for i in ids do
  if Runtime()-st>cap then break;fi;
  P:=SmallGroup(n,i);stats[1]:=stats[1]+1;
  a:=AbelianInvariants(P);
  if Length(a)<3 or Length(a)>4 or not ForAny(a,x->x mod 4=0) or IsAbelian(P) then continue;fi;
  Ms:=EvKernelsToC4(P);t:=EvTriples(P);
  for h in t[2] do
   FTest2(P,h[1],t[1]{h[2]},Ms,stats);
  od;
 od;
 Print("order ",n," visited,equalPhi+invs,nonfaith,strict,strictWiso ",stats," CPU ",Runtime()-st,"\n");
end;;
for n2 in [16,32,64,128] do FSweep2(n2,[1..NumberSmallGroups(n2)],48000);od;
for n2 in [256,512] do FSweep2(n2,List([0..4999],j->1+((j*9973) mod NumberSmallGroups(n2))),47000);od;
