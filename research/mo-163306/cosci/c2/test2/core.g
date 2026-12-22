SkipVerify2:=true;;
Read("cosci/c2/test2/verify.g");;
Core2:=function(R,fs)
 local A,B,L;
 A:=Set(AsList(R)); L:=[Length(A)];
 repeat
  B:=A;
  A:=Filtered(B,x->ForAll(fs,f->Image(f,x) in B and PreImagesRepresentative(f,x) in B));
  if A<>B then Add(L,Length(A));fi;
 until A=B;
 Assert(0,Size(Subgroup(R,A))=Length(A) and ForAll(fs,f->Set(A,x->Image(f,x))=A));
 return L;
end;;
Flag2:=function(P,M,N,G)
 local R,Y,C,F;
 R:=Soc2(P);
 Y:=Concatenation([M,N],G);
 Print("order ",Size(P)," central ranks ",List(Concatenation([P],Y),g->Log2Int(Size(Soc2(g)))),"\n");
 for C in [LowerCentralSeries,DerivedSeries,g->List([1..Log2Int(Exponent(g))],i->Agemo(g,2,i))] do
  F:=List(Y,C);
  Print("flags ",List(F,c->List(c,g->Size(Intersection(g,R)))),"\n");
 od;
end;;
SmallCore2:=function(n,ids,limit)
 local st,i,P,M,N,R,G,t,Ms,r,Q,h,H,l,ks,j;
 st:=Runtime();ks:=[];j:=0;
 for i in ids do
  if Runtime()-st>limit then break;fi;
  j:=j+1;P:=SmallGroup(n,i); R:=Soc2(P);
  if Size(R)<4 or IsAbelian(P) or Length(AbelianInvariants(P))>5 then continue;fi;
  if not ForAny(AbelianInvariants(P),x->x mod 4=0) then continue;fi;
  Ms:=Filtered(EvKernelsToC4(P),g->IsSubset(g,R) and not IsAbelian(g));
  if IsEmpty(Ms) then continue;fi;
  t:=EvTriples(P);
  for r in t[2] do
   N:=r[1]; if not IsSubset(N,R) or not Centre(N)=Centralizer(P,N) then continue;fi;
   M:=First(Ms,g->ClosureGroup(g,N)=P and IdGroup(g)=IdGroup(N));if M=fail then continue;fi;
   G:=t[1]{r[2]};h:=IsomorphismGroups(M,N);
   Q:=First(Combinations(G,2),q->IdGroup(q[1])=IdGroup(q[2]));
   H:=[h];if Q<>fail then Add(H,IsomorphismGroups(Q[1],Q[2]));fi;
   l:=Core2(R,H);Add(ks,[Length(H),l]);
   if Length(ks)=1 or i=696 then
    Print("id ",i," core ",l," quotients ",List([M,N],g->IdGroup(FactorGroup(g,R))),"\n");
    Flag2(P,M,N,G);
   fi;
   break;
  od;
 od;
 Print("core order ",n," visited ",j," stats ",Collected(ks)," CPU ",Runtime()-st,"\n");
end;;
Skip1:=true;;Read("cosci/c2/gen1/check.g");;
for v2 in [B1,A1,A2] do Flag2(v2[1],v2[2],v2[3],OurG(v2));od;
isoB2:=GroupHomomorphismByImages(M1,N1,a1{[1,2,4,5,6,7,8,10,11,12]},a1{[3,4,6,5,9,8,7,11,10,12]});;
Assert(0,IsBijective(isoB2));Print("B core ",Core2(Soc2(P1),[isoB2])," controls visited 3\n");
for n2 in [16,32,64,128] do SmallCore2(n2,Archive2(n2),40000);od;
SmallCore2(256,Archive2(256),45000);
SmallCore2(512,List([0..999],j->1+9973*j),30000);
