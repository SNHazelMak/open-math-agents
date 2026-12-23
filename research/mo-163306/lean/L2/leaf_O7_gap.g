SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c4/test1/lib.g");;

# Check the two-coordinate deficit on index-2 and index-4 sections.
O7Scan:=function(n,ids)
 local clock,id,X,p,x,K,H,D,d,k,j,S,st,tt,A,L,co;
 clock:=Runtime();st:=[0,0,0,0,0,0,0];co:=[];
 for id in ids do
   if Runtime()-clock>45000 then break; fi;
   X:=SmallGroup(n,id);if IsAbelian(X) or Length(AbelianInvariants(X))>5 then continue;fi;
   st[1]:=st[1]+1;
   p:=Polar4(X); x:=CD4(p,X);K:=Sub4(p,x.K);H:=Sub4(p,x.H);
   tt:=EvTriples(X);
   for D in Concatenation(tt[1],List(tt[2],r->r[1]),EvKernelsToC4(X)) do
     d:=CD4(p,D);k:=Index(K,Intersection(K,D));j:=Index(H,Intersection(H,D));
     st[2]:=st[2]+1;
     if k>1 then
       st[3]:=st[3]+1;
       Assert(0,x.m>=4*d.m);
       if x.m=4*d.m then
         st[4]:=st[4]+1;
         A:=Sub4(p,d.H); L:=Sub4(p,d.K);
         Assert(0,2*Size(ClosureGroup(H,A))*Size(Intersection(K,L))=x.m);
         Assert(0,2*Size(Intersection(H,A))*Size(ClosureGroup(K,L))=x.m);
       fi;
     fi;
     if Index(X,D)<>4 or not IsCyclic(X/D) then continue;fi;
     S:=Soc2(D);
     if Index(S,Centralizer(S,X))<>2 then continue;fi;
     st[5]:=st[5]+1;
     Assert(0,k<=2);
     if k=2 then
       st[6]:=st[6]+1;
       Assert(0,x.m=4*d.m);
       if IsSubset(D,Soc2(X)) and SizeBlist(x.H)=2*SizeBlist(d.H) and j=2 then
         st[7]:=st[7]+1;
         AddSet(co,id);
       fi;
     fi;
   od;
 od;
 Print("order ",n," [groups,sections,escaping,sharp,rank1cyclic,escapedcyclic,controls] ",st," control IDs ",co,"\n");
end;;
if not IsBound(O7ControlsOnly) then
 for n7 in [16,32,64,128] do O7Scan(n7,[1..NumberSmallGroups(n7)]);od;
fi;

# Direct products: the CD extrema and measure multiply (project a
# commuting pair to each factor). These controls do not demand M ~ N.
O7Controls:=function()
 local id,p,x,K,H,D,d,j,S,T1,T2,B1,B2,Y,g1,g2,P,M,N,U,W,R,C,L,E,
       hM,kM,hN,kN,kP,hP,c0,prod,fac,nok,matched;
 fac:=function(p,X)
   local d;
   d:=CD4(p,X);return [Sub4(p,d.H),Sub4(p,d.K)];
 end;
 T1:=SmallGroup(32,27);p:=Polar4(T1);
 B1:=First(EvTriples(T1)[2],r->IsElementaryAbelian(r[1]) and Size(r[1])=8
    and ForAll(Filtered(MaximalSubgroups(T1),g->IsSubset(g,r[1])),
       g->Index(r[1],Centralizer(r[1],g))=2));
 Assert(0,B1<>fail);B1:=B1[1];
 Y:=Filtered(MaximalSubgroups(T1),g->IsSubset(g,B1));
 Assert(0,Length(Set(Y,IdGroup))=1);
 g1:=List(Concatenation([T1,B1],Y),g->fac(p,g));
 nok:=0;matched:=0;
 for id in [45,88,104,113] do
  T2:=SmallGroup(64,id);p:=Polar4(T2);x:=CD4(p,T2);
  K:=Sub4(p,x.K);H:=Sub4(p,x.H);
  for B2 in EvKernelsToC4(T2) do
   d:=CD4(p,B2);S:=Soc2(B2);
   if Index(S,Centralizer(S,T2))<>2 or not IsSubset(B2,Soc2(T2))
      or Index(H,Intersection(H,B2))<>2 or Index(K,Intersection(K,B2))<>2
      or Size(H)<>2*SizeBlist(d.H) then continue;fi;
   g2:=[fac(p,T2),fac(p,B2)];
   P:=DirectProduct(T1,T2);
   prod:={a,b}->ClosureGroup(Image(Embedding(P,1),a),Image(Embedding(P,2),b));
   M:=prod(T1,B2);N:=prod(B1,T2);D:=prod(B1,B2);
   U:=Soc2(M);W:=Soc2(N);R:=Soc2(P);
   Assert(0,Index(W,R)=2 and Index(Soc2(D),U)=2 and IsSubset(D,W));
   hM:=prod(g1[1][1],g2[2][1]);kM:=prod(g1[1][2],g2[2][2]);
   hN:=prod(g1[2][1],g2[1][1]);kN:=prod(g1[2][2],g2[1][2]);
   hP:=prod(g1[1][1],g2[1][1]);kP:=prod(g1[1][2],g2[1][2]);
   Assert(0,Size(hM)=Size(hN) and Size(kM)=Size(kN));
   C:=prod(g1[3][2],g2[1][2]);
   for j in [3..5] do
     Assert(0,C=prod(g1[j][2],g2[1][2]) and Index(prod(g1[j][1],g2[1][1]),hN)=2);
   od;
   L:=Centralizer(P,C);E:=Intersection(L,M);c0:=Intersection(C,D);
   Assert(0,IsSubset(E,kM) and IsSubset(hM,c0));
   Assert(0,Index(kP,Intersection(kP,M))=2 and Index(kP,Intersection(kP,N))=4);
   Assert(0,ClosureGroup(kM,C)=ClosureGroup(kP,U));
   Assert(0,Size(Centralizer(P,ClosureGroup(kM,C)))*Size(ClosureGroup(kM,C))=Size(hP)*Size(kP));
   Assert(0,Size(hP)*Size(kP)=4*Size(hM)*Size(kM));
   nok:=nok+1;
   if AbelianInvariants(kM)=AbelianInvariants(kN) then matched:=matched+1;fi;
  od;
 od;
 Print("product sections at 2048: ",nok,"; matching bottom type: ",matched,"\n");
end;;
O7Controls();

# Aligned H_v models. Use a common T with three generators and choose
# z_1,z_2 independent of F'; k_v^2 varies linearly in v.
O7Counts:=function()
 local i,j,l,a,g,X,rel,C,CK,w,v,h,actual,exp,F,n,common,b,counts;
 n:=0;common:=0;
 for i in [0,1] do
  for j in [0,1] do
   for l in [0..3] do
    # F is abelian, or an extraspecial factor times a central plane.
    # c^2 is trivial, or the third vector of T.
    a:=GeneratorsOfGroup(FreeGroup(9));rel:=SingleCollector(a,2);
    SetConjugate(rel,3,1,a[3]*a[7]);SetConjugate(rel,3,2,a[3]*a[8]);
    if i=1 then SetConjugate(rel,6,5,a[6]*a[9]);fi;
    if j=1 then SetPower(rel,4,a[9]);fi;
    if l mod 2=1 then SetPower(rel,1,a[7]);fi;
    if l>=2 then SetPower(rel,2,a[7]);fi;
    X:=GroupByRws(rel);g:=Pcgs(X);
    w:=g[3];C:=Subgroup(X,g{[4,7,8,9]});CK:=FrattiniSubgroup(C);
    if i=0 then F:=Subgroup(X,g{[7,8,9]});else F:=Subgroup(X,g{[5..9]});fi;
    counts:=[];
    for v in [g[1],g[2],g[1]*g[2]] do
     h:=ClosureGroup(ClosureGroup(ClosureGroup(F,C),w),v);
     Assert(0,Centre(h)=C);
     actual:=Number(RightTransversal(h,C),y->y^2 in CK
            and Size(Group(List(AsList(h),z->Comm(y,z))))=2);
     b:=Number(RightTransversal(ClosureGroup(F,C),C),y->y^2 in CK
            and Size(Group(List(AsList(F),z->Comm(y,z))))=2);
     exp:=1+Number([v,w*v],y->y^2 in CK);
     Assert(0,actual=b+exp);Add(counts,actual);
    od;
    n:=n+1;
    if Length(Set(counts))=1 then
     common:=common+1;Assert(0,l=0);
    fi;
   od;
  od;
 od;
 Print("aligned models: ",n," triples, equal counts: ",common,"\n");
end;;
O7Counts();

# Scalar commutator test: two lifts, w, k. The free cross terms
# involving k allow every value in a central elementary three-space.
O7Scalar:=function()
 local V,D,f,forms,a,b,l,v,counts,zz,n;
 V:=AsList(GF(2)^3);D:=Zero(V[1]);n:=0;
 zz:=Filtered(V,x->x<>D and IsZero(x[3]));
 for a in V do for b in V do for l in Difference(V,[D]) do
  counts:=[];
  for v in zz do
   forms:=List(V,f->[[D*f,l*f,D*f,a*f],[l*f,D*f,D*f,b*f],
                  [D*f,D*f,D*f,v*f],[a*f,b*f,v*f,D*f]]);
   Add(counts,Number(forms,m->RankMat(m)=4));
  od;
  Assert(0,(Length(Set(counts))=1)=(not l in zz));n:=n+1;
 od;od;od;
 Print("scalar-form triples: ",n,"\n");
end;;
O7Scalar();

# Quotients of size 16 and the two-dimensional residual operator tests.
O7SmallRow:=function()
 local L,Q,w,Y,V,idx,rows,W,Z,d,e,maps,a,b,h,joint,mixed,sq,count;
 rows:=[];count:=0;
 for idx in [1..14] do
  L:=SmallGroup(16,idx);
  for Q in MaximalSubgroups(L) do
   for w in Filtered(AsList(Intersection(Q,Centre(L))),x->Order(x)=2) do
    Y:=L/Group(w);
    if IdGroup(Q)<>IdGroup(Y) then continue;fi;
    count:=count+1;
    if ForAny(AsList(L),x->x^4=w) then continue;fi;
    Assert(0,IsAbelian(Q));
    # A primitive w cannot map to the involution of a cyclic subgroup of order four.
    if IsCyclic(Q/Group(w)) and not w in FrattiniSubgroup(Q) then continue;fi;
    Assert(0,IsElementaryAbelian(Q/Group(w)));
    AddSet(rows,IdGroup(Q));
   od;
  od;
 od;
 Print("quotient markings: ",count,"; preliminary surviving order-8 IDs: ",rows,"\n");
 V:=AsList(GF(2)^2);W:=AsList(GF(2)^3);Z:=Zero(W[1]);maps:=Tuples(W,2);
 joint:=0;mixed:=0;sq:=0;
 for d in maps do for e in maps do
  if RankMat(List([1,2],i->Concatenation(d[i],e[i])))<2 then continue;fi;
  joint:=joint+1;
  for a in Filtered(V,x->x*d=Z) do for b in Filtered(V,x->x*e=Z) do
   if a*e=b*d and a*e<>Z then
    mixed:=mixed+1;
    Assert(0,RankMat(Concatenation(d,e))=1);
   fi;
   for h in V do
    if a*e=h*d and b*d=h*e and (h*d<>Z or h*e<>Z) then
     sq:=sq+1;
     Assert(0,RankMat([h*d,h*e])=RankMat(Concatenation(d,e)));
    fi;
   od;
  od;od;
 od;od;
 Print("jointly faithful matrix pairs: ",joint,"; nonzero mixed: ",mixed,
       "; nonzero square-commutator rows: ",sq,"\n");
end;;
O7SmallRow();

# A two-dimensional second centre, and a cyclic commutator quotient.
O7Layers:=function()
 local V,R,a,b,t,z,v,shift,rows,Y,count,s,c,m,L,A,i,y,r,q,k,vals;
 V:=AsList(GF(2)^3);R:=Filtered(V,x->IsZero(x[3]) and not IsZero(x));
 count:=0;
 for a in V do for b in V do for t in V do
  rows:=[a,b,t];
  if RankMat(rows)<>2 or ForAll(rows,x->IsZero(x[3])) then continue;fi;
  for v in R do
   shift:=List(rows,x->x+x[3]*v);
   if RankMat(Concatenation(rows,shift))=2 then continue;fi;
   for z in R do
    Y:=[a,b,t+z];
    if RankMat(Y)<>2 or RankMat(Concatenation(Y,shift))<>2 then continue;fi;
    Assert(0,RankMat([a,b])=1 and RankMat(Concatenation(rows,[z]))=3);
    count:=count+1;
   od;
  od;
 od;od;od;
 Print("moving second-centre rows: ",count,"\n");
 count:=0;
 for s in [2..6] do
  q:=2^(s+1);
  for c in [1,5..q-3] do for m in [0..s-1] do
   L:=2^(s-m);vals:=[];
   for A in [0,2^m..q-2^m] do
    y:=A;r:=0;k:=0;
    for i in [1..L] do
     k:=(k+y) mod q;r:=(r+(i-1)*A) mod 2;y:=(c*y) mod q;
    od;
    Assert(0,r=0);AddSet(vals,k);count:=count+1;
   od;
   Assert(0,vals=[0,2^s]);
  od;od;
 od;
 Print("cyclic norm rows: ",count,"\n");
end;;
O7Layers();
