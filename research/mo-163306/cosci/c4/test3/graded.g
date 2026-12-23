SizeScreen([4000,24]);;
SkipVerify2:=true;;
Read("cosci/c2/test2/verify.g");;
T3:=X->Omega(X,2,1);;
B3:=X->Soc2(T3(X));;
Term3:=function(X,j)
 local l;
 l:=LowerCentralSeries(X);return l[Minimum(j,Length(l))];
end;;
New3:=function() return List([1..15],i->0);end;;
Header3:="parents,isoCase2,escape,noncentralD,noncentralN,class>=3,weights,hit,hitNoncentralD,hitNoncentralN,hitProper,hitNontrivialTail,extraWeight,fullGuard,hitAtTop";;
Check3:=function(P,M,N,G,w,s)
 local D,I,z,Y,Z,y,c,a,j,g,nonD,nonN,L,b,h,C,good;
 s[3]:=s[3]+1;
 D:=Intersection(M,N);I:=B3(D);Y:=B3(M);Z:=B3(N);
 z:=First(GeneratorsOfGroup(Y),x->not x in D);
 Assert(0,z<>fail and Y=ClosureGroup(I,z) and Z=ClosureGroup(I,w));
 Assert(0,T3(M)=ClosureGroup(T3(D),z) and T3(N)=ClosureGroup(T3(D),w));
 Assert(0,IsSubset(I,CommutatorSubgroup(Group(z),P)));
 y:=PositionProperty(G,g->z in g);
 nonD:=not IsSubset(Centre(D),I);
 nonN:=not IsSubset(Centre(N),I);
 if nonD then s[4]:=s[4]+1;fi;
 if nonN then s[5]:=s[5]+1;fi;
 c:=NilpotencyClassOfGroup(N);
 if c>=3 then s[6]:=s[6]+1;fi;
 a:=I;b:=Y;
 for j in [3..Maximum(c,3)] do
  a:=CommutatorSubgroup(a,N);b:=CommutatorSubgroup(b,M);
  if j<=c then s[7]:=s[7]+1;fi;
  if IsSubset(Term3(N,j),a) then
   Assert(0,IsSubset(Term3(M,j),b));
   Assert(0,Term3(G[y],j)=Term3(N,j));
   for g in G do
    if g<>G[y] then Assert(0,Term3(Intersection(M,g),j)=Term3(M,j));fi;
   od;
   if j>c then s[13]:=s[13]+1;continue;fi;
   s[8]:=s[8]+1;
   if nonD then s[9]:=s[9]+1;fi;
   if nonN then s[10]:=s[10]+1;fi;
   if not IsTrivial(a) then s[11]:=s[11]+1;fi;
   if j<c then s[12]:=s[12]+1;fi;
   if j=c then s[15]:=s[15]+1;fi;
  fi;
 od;
 good:=IsSubset(D,Soc2(M)) and Centralizer(P,N)=Centre(N) and Length(Set(G,g->Size(Soc2(g))))=1 and ForAll(G,g->Inv2(g)>Inv2(N));
 if good then s[14]:=s[14]+1;fi;
 if IsBound(Extra3) then CallFuncList(ValueGlobal("Extra3"),[P,M,N,G,D,I,Y,Z,w,z,y]);fi;
end;;
Parent3:=function(P,s)
 local a,Ms,t,r,N,W,G,M,w,mids,f,i,eq;
 s[1]:=s[1]+1;
 a:=AbelianInvariants(P);
 if Length(a)<3 or Maximum(a)<4 or IsAbelian(P) then return;fi;
 Ms:=EvKernelsToC4(P);t:=EvTriples(P);
 if Size(P)<=1024 then f:=IdGroup;
 else f:=X->[AbelianInvariants(X),AbelianInvariants(Centre(X)),List(LowerCentralSeries(X),Size),Size(T3(X))];fi;
 mids:=List(Ms,f);
 for r in t[2] do
  N:=r[1];if IsAbelian(N) then continue;fi;
  eq:=Positions(mids,f(N));if IsEmpty(eq) then continue;fi;
  W:=Soc2(N);G:=t[1]{r[2]};
  for i in eq do
   M:=Ms[i];
   if not ForAny(GeneratorsOfGroup(N),x->not x^2 in M) then continue;fi;
   if Size(P)>1024 and not EvIso(M,N) then continue;fi;
   s[2]:=s[2]+1;
   w:=First(GeneratorsOfGroup(W),x->not x in M);
   if w<>fail then Check3(P,M,N,G,w,s);fi;
  od;
 od;
end;;
Sweep3:=function(n,ids,cap)
 local st,s,i,P;
 st:=Runtime();s:=New3();
 for i in ids do
  if Runtime()-st>cap then break;fi;
  if IsInt(i) then P:=SmallGroup(n,i);else P:=DirectProduct(SmallGroup(i[1],i[2]),CyclicGroup(IsPcGroup,n/i[1]));fi;
  Parent3(P,s);
  if s[1] mod 500=0 then Print("progress ",n," ",s," cpu-ms ",Runtime()-st,"\n");fi;
 od;
 Print("order ",n," of ",Length(ids)," ",s," cpu-ms ",Runtime()-st,"\n");
 return s[1];
end;;
Ids3:=Concatenation([[128,560],[256,1736],[256,3755]],Set(Concatenation(
 List([0..999],j->1+9973*j), List([0..5175],j->1+2027*j),
 List(Filtered(SplitString(StringFile("cosci/c2/test1/triple512_sample.txt"),",\r\n"),x->Length(x)>0),Int))));;
Assert(0,ForAll(Ids3,x->IsList(x) or (IsInt(x) and x>0 and x<=NumberSmallGroups(512))));
Print(Header3,"\n");
