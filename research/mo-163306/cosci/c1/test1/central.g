SizeScreen([4000,24]);;
Read("evolve/evaluate.g");;
ID4:=Y->Omega(Intersection(Centre(Y),DerivedSubgroup(Y)),2,1);;
TestCent4:=function(P,M,N,G,S,known)
 local H,F,J,U,D,X,A,T,E,t,a,L,m,q,s,k,phi,R,Y,w,c,Z,b,e,f,i;
 S[1]:=S[1]+1;
 H:=DerivedSubgroup(M); F:=DerivedSubgroup(N); J:=Intersection(H,F);
 if Index(H,J)<>2 or Index(F,J)<>2 or not IsSubgroup(Centre(P),J) then return;fi;
 S[2]:=S[2]+1;
 U:=ClosureGroup(H,F); D:=Intersection(M,N); X:=DerivedSubgroup(P);
 Assert(0,IsAbelian(U) and IsSubgroup(Centralizer(P,X),U));
 Assert(0,Exponent(CommutatorSubgroup(U,P))<=2);
 t:=First(Pcgs(N),x->not x^2 in D); A:=List(G,DerivedSubgroup);
 L:=List(G,g->First(Pcgs(Intersection(g,M)),x->not x in D));
 for i in [1..3] do
  c:=Comm(L[i],t);
  Assert(0,c^2 in U and IsSubgroup(ClosureGroup(U,c),A[i]));
 od;
 phi:=NaturalHomomorphismByNormalSubgroup(P,J);
 E:=PreImage(phi,Centre(Image(phi,N)));
 Assert(0,Index(N,E)=4);
 if known or EvIso(Image(phi,M),Image(phi,N)) then
  S[3]:=S[3]+1;
  Assert(0,ForAny(L,x->ForAll(Pcgs(D),d->Comm(d,x) in J)));
  if Length(Set(A,Size))=1 then
   S[4]:=S[4]+1;
   Assert(0,Index(A[1],F)<=2);
   if not IsSubgroup(J,CommutatorSubgroup(D,M)) then Assert(0,ForAll(A,B->B=U));fi;
  fi;
  if IsSubgroup(J,CommutatorSubgroup(D,M)) and Exponent(J)<=2 and (known or EvIso(M,N)) and ID4(M)=J and ID4(N)=J then
   S[5]:=S[5]+1;
   Assert(0,EvIso(D,E) and DerivedSubgroup(D)=DerivedSubgroup(E));
   Assert(0,ClosureGroup(Intersection(D,E),Centre(D))=D);
   Assert(0,IsSubgroup(Centralizer(P,M),F));
  fi;
 fi;
 if not (IsSubgroup(Centre(M),H) and IsSubgroup(Centre(N),F)) then return;fi;
 S[6]:=S[6]+1;
 Assert(0,IsSubgroup(Centre(D),U));
 if (IsSubgroup(Centre(P),H) and IsSubgroup(Centralizer(P,D),X)) or
    Number([1..3],i->Comm(L[i],t) in ClosureGroup(U,Centre(G[i])))>=2 then
  S[7]:=S[7]+1;
  Assert(0,NilpotencyClassOfGroup(P)<=3 and Exponent(CommutatorSubgroup(X,P))<=2);
  Assert(0,IsSubgroup(Centralizer(P,D),X));
  for i in [1..3] do
   Z:=Centralizer(G[i],A[i]);
   if Z<>G[i] then
    Assert(0,IsSubgroup(U,DerivedSubgroup(Z)) and IsSubgroup(Z,D));S[8]:=S[8]+1;
   fi;
  od;
 fi;
end;;
Cent4Run:=function(n,ids)
 local S,P,id,T,s,L,M,N,m,k,U;
 S:=[0,0,0,0,0,0,0,0];k:=0;
 for id in ids do
  P:=SmallGroup(n,id);
  if Length(AbelianInvariants(P))<3 or Maximum(AbelianInvariants(P))<4 then continue;fi;
  T:=EvTriples(P);L:=EvKernelsToC4(P);k:=k+1;
  for s in T[2] do
   N:=s[1];
   for M in L do
    if Size(DerivedSubgroup(M))=Size(DerivedSubgroup(N)) and Size(ClosureGroup(M,N))=n then
      TestCent4(P,M,N,T[1]{s[2]},S,false);
    fi;
   od;
   if S[1]>=500 then break;fi;
  od;
  if S[1]>=500 or k>=24 then break;fi;
 od;
 Print(n," ",S,"\n");
end;;
for n4 in [16,32,64] do Cent4Run(n4,[1..NumberSmallGroups(n4)]);od;
Cent4Run(128,Concatenation([696,698,699,1044,1080],[1000..1100]));
Cent4Run(256,Concatenation([13875,14226,4689,14044,13632],[10000..10100]));
Cent4Run(512,Concatenation([1..250],[10000,25000..205000]));
RunKnown4:=function(P)
 local a,M,N,ix,iy,phi,S;
 a:=Pcgs(P);ix:=Difference([1..Length(a)],[3,9]);iy:=[3,4,6,5,9,8,7,11,10];
 if Length(a)=12 then Add(iy,12);fi;
 M:=Subgroup(P,a{ix});N:=Subgroup(P,a{[3..Length(a)]});
 phi:=GroupHomomorphismByImages(M,N,a{ix},a{iy});
 Assert(0,phi<>fail and IsBijective(phi) and Image(phi,Intersection(DerivedSubgroup(M),DerivedSubgroup(N)))=Intersection(DerivedSubgroup(M),DerivedSubgroup(N)));
 S:=[0,0,0,0,0,0,0,0];
 TestCent4(P,M,N,List([a[1],a[2],a[1]*a[2]],x->ClosureGroup(N,x)),S,true);
 return S;
end;;
for f4 in ["cand_cross.g","cand_stem.g"] do
 Read(Concatenation("cosci/c1/test1/",f4));
 Print(f4," ",RunKnown4(Candidate()),"\n");
od;
QUIT;
