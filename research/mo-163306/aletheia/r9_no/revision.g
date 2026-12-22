revision9:=true;;
Read("aletheia/r9_no/boundary.g");;
Cap9:=function()
 if Runtime()-start9>180000 then Error("CPU cap in revision tests"); fi;
end;;
Cover9:=function()
 local n,i,F,L,S,T,U,W,ids,counts;
 ids:=0; counts:=[0,0,0];
 for n in [16,32] do
  for i in [1..NrSmallGroups(n)] do
   Cap9(); ids:=ids+1; F:=SmallGroup(n,i); L:=phi9(F);
   if Size(L)<>2 then continue; fi;
   S:=MaximalSubgroups(F);
   for T in Combinations(S,3) do
    if Index(F,Intersection(T))<>4 then continue; fi;
    counts[1]:=counts[1]+1;
    Assert(0,ForAll(Elements(F),f->ForAny(T,Y->f in Y)));
    U:=List(T,phi9);
    Assert(0,ClosureGroup(ClosureGroup(U[1],U[2]),U[3])=L);
    if Length(Set(U,Size))=1 then
     counts[2]:=counts[2]+1; Assert(0,ForAll(U,u->u=L));
    fi;
   od;
   for W in S do
    if not IsSubgroup(W,L) then Error("bad Frattini"); fi;
    counts[3]:=counts[3]+1;
   od;
  od;
 od;
 Print("IDs visited ",ids," covering triples / equal Phi / maxima ",counts,"\n");
end;;
Squares9:=function()
 local X,v,w,k,a,b,p,q,j,S,s,t,z,n,m,l,Y,u,r;
 X:=GF(2)^4; v:=BasisVectors(Basis(X)); w:=v[1]; k:=v[2]; a:=v[3]; b:=v[4]; z:=Zero(X);
 p:=[a,a,z,z]; q:=[b,b,z,z];
 n:=[0,0,0,0]; m:=ShallowCopy(n); l:=ShallowCopy(n);
 for j in [1..4] do
  for S in Subspaces(X,4-j) do
   Cap9(); n[j]:=n[j]+1;
   if not ForAll(BasisVectors(Basis(S)),u->u*p in S and u*q in S) then continue; fi;
   m[j]:=m[j]+1;
   if not ForAny(X,u->u*p in S and u*q+a in S) or
      not ForAny(X,u->u*q in S and u*p+b in S) then continue; fi;
   l[j]:=l[j]+1;
   Assert(0,a in S and b in S and j<=2);
  od;
 od;
 Print("universal U0 dimensions 1..4: quotients, stable, square-compatible ",n," ",m," ",l,"\n");
end;;
Joint9:=function()
 local ids,ct,i,P,S,K,T,B,U,Q,L,G,Z,j,W,Y,D;
 ids:=0; ct:=[0,0,0,0,0];
 for i in [1..NrSmallGroups(32)] do
  Cap9(); ids:=ids+1; P:=SmallGroup(32,i); S:=NormalSubgroups(P);
  D:=DerivedSubgroup(P);
  for Y in Filtered(S,y->IsSubgroup(D,y) and Size(phi9(y))>1) do
   K:=phi9(Y);
   if not IsSubgroup(K,CommutatorSubgroup(Y,P)) then continue; fi;
   U:=ClosureGroup(phi9(K),CommutatorSubgroup(K,P));
   Assert(0,U<>K and IsSubgroup(U,CommutatorSubgroup(Y,D)));
   ct[5]:=ct[5]+1;
  od;
  for K in Filtered(S,k->Size(k)>1 and IsElementaryAbelian(k)) do
   U:=CommutatorSubgroup(K,P); Assert(0,U<>K);
   for T in Filtered(S,t->Size(t)=Size(K) and IsElementaryAbelian(t)) do
    L:=Intersection(K,T);
    if Index(K,L)>2 then continue; fi;
    ct[1]:=ct[1]+1;
    B:=ClosureGroup(U,CommutatorSubgroup(T,P));
    Assert(0,IsSubgroup(L,B));
    if Index(T,B)<>2 then continue; fi;
    Assert(0,L=B or T=K);
    if T<>K then ct[2]:=ct[2]+1; fi;
    if B<>U then ct[3]:=ct[3]+1; fi;
    for Z in Filtered(S,z->IsSubgroup(K,z) and ClosureGroup(z,B)=K) do
     if IsSubgroup(ClosureGroup(Z,U),B) then
      ct[4]:=ct[4]+1; Assert(0,Z=K);
     fi;
    od;
   od;
  od;
 od;
 Print("IDs visited ",ids," joint pairs / unequal cyclic images / extra commutators / lifts / Frattini ",ct,"\n");
end;;
RevLayers9:=function(mode)
 local data,P,M,N,gs,t,h,D,F,H,J,K,T,B,R,Z,aa,ff,w,k,j,i,e,a,b,u,L,ls,s,r,v,c,Q,alts,y,g,diag,V;
 Cap9(); data:=BuildBoundary9(mode);
 P:=data[1]; M:=data[2]; N:=data[3]; gs:=data[4]; t:=data[5]; h:=data[6];
 F:=DerivedSubgroup(N); H:=DerivedSubgroup(M); J:=Intersection(H,F);
 K:=BoundR9(N); T:=BoundR9(M); D:=DerivedSubgroup(P);
 B:=ClosureGroup(CommutatorSubgroup(K,P),CommutatorSubgroup(T,P));
 R:=List(gs,x->BoundR9(ClosureGroup(N,x)));
 Z:=List([1..3],i->CommutatorSubgroup(R[i],ClosureGroup(N,gs[i])));
 Print("mode ",mode," size ",Size(P)," F H J K T B ",List([F,H,J,K,T,B],Size)," R ",List(R,Size)," Z ",List(Z,Size),"\n");
 Assert(0,D=Intersection(M,N) and IsElementaryAbelian(F) and IsElementaryAbelian(H));
 Assert(0,Length(Set(R))=3 and ForAll(R,Y->Index(F,Y)=2) and Index(F,Intersection(R))=4);
 Assert(0,ForAll(Elements(F),u->ForAny(R,Y->u in Y)));
 if Size(H)=Size(F) then Assert(0,J in R and h in H and not h in J); fi;
 aa:=List(gs,g->Comm(t,g)); ff:=List(aa,a->Comm(a,t));
 w:=Comm(aa[1],aa[2]); k:=Comm(h,t); L:=ClosureGroup(K,[w,k]);
 Assert(0,L=Intersection(R) and ff[1]*ff[2]*ff[3] in L);
 for i in [1..3] do
  Assert(0,R[i]=ClosureGroup(L,ff[i]) and aa[i]^2 in L);
  Assert(0,Comm(aa[i],h) in K and Comm(h,gs[i]) in ClosureGroup(K,w*k));
  for j in [1..3] do
   e:=Comm(ff[i],gs[j]);
   if i=j then Assert(0,e in B);
   else Assert(0,e*w*k in K and Comm(e,gs[j]) in B); fi;
   Assert(0,Comm(aa[i]^2,gs[j]) in B and Comm(e,t) in ClosureGroup(Z[i],CommutatorSubgroup(K,P)));
  od;
 od;
 Assert(0,IsSubgroup(ClosureGroup(K,T),CommutatorSubgroup(F,P)));
 Assert(0,IsSubgroup(B,CommutatorSubgroup(F,D)) and IsSubgroup(B,CommutatorSubgroup(Group(h),D)));
 Assert(0,IsSubgroup(B,CommutatorSubgroup(L,P)) and Comm(h,t^2) in B);
 Assert(0,ForAll([1..3],i->ClosureGroup(Z[i],B)=ClosureGroup(B,Comm(ff[i],t))));
 Assert(0,IsSubgroup(B,CommutatorSubgroup(Group(w),P)));
 Assert(0,ClosureGroup(B,List(ff,f->Comm(f,t)))=K);
 Assert(0,Index(T,B)<=2);
 if Size(K)=Size(T) then
  Assert(0,Index(K,B)=2 and Number(Z,z->z=K)=2 and Number(Z,z->IsSubgroup(B,z))=1);
 fi;
 alts:=0;
 for ls in PermutationsList(gs) do
  for y in [t,t^(-1),t*aa[1],t*aa[2]] do
   Cap9();
   a:=List(ls,g->Comm(y,g)); b:=List(a,x->Comm(x,y));
   Q:=List(b,x->List(ls,g->Comm(x,g)));
   Assert(0,ForAll([1..3],i->Q[i][i] in B and Product(Q[i]) in B and Product(List(Q,r->r[i])) in B));
   Assert(0,ForAll([1..3],i->ForAll([1..3],j->i=j or Q[i][j]*Q[1][2] in B)));
   if K=T and h in H then
    Assert(0,Comm(a[1],ls[2])*h in J and Comm(a[2],ls[1])*h in J);
   fi;
   alts:=alts+1;
  od;
 od;
 Print("  ordered lift tests ",alts,"\n");
end;;
for u9 in [1..4] do RevLayers9(u9); od;
Squares9();
Cover9();
Joint9();
Print("CPU ms ",Runtime()-start9," revision complete\n");
QUIT_GAP(0);
