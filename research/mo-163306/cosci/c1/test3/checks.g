SizeScreen([4000,24]);;
OnlyFunctions:=true;;
Read("cosci/c1/gen1/probe.g");;
nd:=g->Size(DerivedSubgroup(g));;
clockH:=function() return QuoInt(NanosecondsSinceEpoch(),10^6); end;;
ti:=clockH();;
CliffH:=function(H,X,s)
  local I,J,T,U,fus,res,rest,cls,indices,V,k,bx,ch,rr,deg,d,rho,a,mult,orb,i,j,F,rows,r,z,xx,l,kk,n;
  T:=CharacterTable(H); U:=CharacterTable(X);
  I:=Irr(T); J:=Irr(U);
  cls:=ConjugacyClasses(T); xx:=ConjugacyClasses(U);
  fus:=List(cls,c->PositionProperty(xx,z->Representative(c) in z));
  res:=List(J,ch->ValuesOfClassFunction(ch){fus});
  rest:=MatScalarProducts(T,I,res);
  Assert(0,Length(rest)=Length(J));
  indices:=Index(X,H);
  for i in [1..Length(I)] do
    rows:=Filtered([1..Length(J)],j->rest[j][i]<>0);
    r:=Length(rows);
    mult:=rest[rows[1]][i];
    orb:=Number(rest[rows[1]],m->m<>0);
    Assert(0,r*mult^2*orb=indices);
    Assert(0,ForAll(rows,j->J[j][1]=I[i][1]*orb*mult and rest[j][i]=mult));
    if IsCyclic(X/H) then Assert(0,mult=1); fi;
    if mult>1 then s[3]:=s[3]+1; fi;
    s[2]:=s[2]+1;
  od;
  for k in [1..Log2Int(Exponent(X))] do
    n:=2^k;
    if n mod Exponent(X/H)<>0 then continue; fi;
    F:=Indicator(U,J,n);
    bx:=List(I,ch->0);
    # A single constituent of the restriction is not X-invariant.
    for z in Collected(List(Elements(X),x->x^n)) do
      l:=z[1];
      kk:=PositionProperty(cls,c->l in c);
      bx:=bx+z[2]*List(I,ch->ch[kk]);
    od;
    bx:=bx/Size(X);
    for i in [1..Length(I)] do
      rows:=Filtered([1..Length(J)],j->rest[j][i]<>0);
      if not ForAll(rows,j->F[j]*I[i][1]=bx[i]*J[j][1]) then
        Print("mismatch ",[Size(H),Size(X),n,i,rows,F{rows},bx[i],I[i],List(rows,j->res[j]),fus],"\n");
        Error("direct power sum mismatch");
      fi;
      if indices=2 and k=1 then
        a:=2*bx[i]-Indicator(T,[I[i]],2)[1];
        if a<>0 then
          l:=First(GeneratorsOfGroup(X),g->not g in H);
          Assert(0,ForAll([1..Length(cls)],j->ComplexConjugate(I[i][j])=I[i][PositionProperty(cls,c->Representative(cls[j])^l in c)]));
        fi;
      fi;
      s[4]:=s[4]+Length(rows);
    od;
  od;
end;;
TwoMaxH:=function(P,s)
  local ms,t,F,r,L;
  ms:=MaximalSubgroups(P); F:=nd(P); r:=Minimum(List(ms,nd));
  for t in Combinations(ms,2) do
    Assert(0,F<=2*nd(t[1])*nd(t[2]));
    s[5]:=s[5]+1;
    if F=2*nd(t[1])*nd(t[2]) then s[6]:=s[6]+1; fi;
  od;
  if F>8*r^4 then
    Assert(0,Number(ms,l->nd(l)=r)=1);
    s[7]:=s[7]+1;
  fi;
end;;
MarkH:=function(P,M,N,G,s)
  local D,L,A,r,f,E,Ev,t,v,U,LL,AA,AL;
  D:=Intersection(M,N);
  Assert(0,Index(P,D)=16);
  s[1]:=s[1]+1;
  for U in Concatenation([M,N],G) do CliffH(D,U,s); od;
  for U in G do CliffH(N,U,s); od;
  for L in MaximalSubgroups(N) do
    if not IsSubgroup(L,D) then Assert(0,nd(N)<=2*nd(L)*nd(D)); fi;
  od;
  for A in MaximalSubgroups(M) do
    if not IsSubgroup(A,D) then Assert(0,nd(M)<=4*nd(A)*nd(D)); fi;
  od;
  if not EvIso(M,N) then return; fi;
  s[8]:=s[8]+1;
  f:=nd(N); r:=Minimum(List(MaximalSubgroups(N),nd));
  LL:=Filtered(MaximalSubgroups(N),l->nd(l)=r and IsNormal(P,l));
  AA:=Filtered(MaximalSubgroups(M),a->nd(a)=r and IsNormal(P,a));
  if f>8*r^4 then Assert(0,Length(LL)=1 and Length(AA)=1); fi;
  for L in LL do for A in AA do
    if Intersection(L,D)<>Intersection(A,D) then Assert(0,f<=4*r^3); continue; fi;
    AL:=ClosureGroup(A,L);
    if IsSubgroup(L,D) then
      s[9]:=s[9]+1;
      Assert(0,Index(P,AL)=4 and nd(AL)<=2*r^2 and Index(ClosureGroup(AL,N),AL)=2);
    else
      s[10]:=s[10]+1;
      Assert(0,Index(P,AL)=2 and Intersection(AL,N)=L and Intersection(AL,M)=A);
      Assert(0,AbelianInvariants(AL/A)=[4] and AbelianInvariants(AL/L)=[2,2]);
      Assert(0,ForAll(G,v->nd(Intersection(v,AL))<=2*r^2));
    fi;
  od; od;
end;;
BatchH:=function(n)
  local s,ids,i,P,u,tt,ms,t,M,N,G,seen,tries;
  s:=List([1..10],j->0); tries:=0;
  if n<=64 then ids:=[1..NrSmallGroups(n)];
  else ids:=List([0..269],j->1+QuoInt(NrSmallGroups(n)*j,270)); fi;
  for i in ids do
    if clockH()-ti>410000 then Print("timecap ",n," ",i,"\n"); break; fi;
    P:=SmallGroup(n,i); tries:=tries+1;
    TwoMaxH(P,s);
    if s[1]>=9 or Length(AbelianInvariants(P))<3 or not ForAny(AbelianInvariants(P),a->a mod 4=0) then continue; fi;
    tt:=EvTriples(P); ms:=EvKernelsToC4(P); seen:=false;
    for t in tt[2] do
      N:=t[1]; G:=tt[1]{t[2]};
      M:=First(ms,m->Size(ClosureGroup(m,N))=n);
      if M<>fail then MarkH(P,M,N,G,s); break; fi;
    od;
  od;
  Print("order ",n," parents ",tries," ",s," ms ",clockH()-ti,"\n");
end;;
Print("marks, inertia characters, nontrivial multiplicities, indicators checked, maximal pairs, sharp, numerical gaps, iso kernels, aligned inside, aligned outside\n");
for ns in [128,256,512,16,32,64] do BatchH(ns); od;
Print("checks done\n");
