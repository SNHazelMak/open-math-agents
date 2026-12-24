SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Traverse the whole CD lattice, including cases where the top is proper.
Col9 := function(G, ct)
 local L,D,C,Z,H,B,m,x,y,i,j,k,r,s,c,c0,T,low,els,e,join,u,v,w,z,
       lab,ids,ln,t,sub,step,Q,R,b,a,old,idx,pre,p,atoms,rr,ext;
 C:=Set(List(Elements(G),g->Centralizer(G,g)));
 L:=[G];
 for x in C do L:=Set(Concatenation(L,List(L,g->Intersection(g,x)))); od;
 m:=Maximum(List(L,g->Size(g)*Size(Centralizer(G,g))));
 L:=Filtered(L,g->Size(g)*Size(Centralizer(G,g))=m);
 SortBy(L,Size);
 B:=L[1]; H:=L[Length(L)]; D:=List(L,g->Centralizer(G,g));
 lab:=[[]];
 for i in [2..Length(L)] do
   pre:=[];
   for j in Reversed([1..i-1]) do
     if not IsSubgroup(L[i],L[j]) or ForAny(pre,k->IsSubgroup(L[k],L[j])) then continue; fi;
     Add(pre,j);
     c:=[Index(L[i],L[j]),CommutatorSubgroup(L[i],D[j])];
     T:=ShallowCopy(lab[j]); Add(T,c); Sort(T);
     if IsBound(lab[i]) then Assert(0,T=lab[i]); fi;
     lab[i]:=T;
   od;
 od;
 ct[1]:=ct[1]+1;
 if not IsElementaryAbelian(B) or ForAny(Last(lab),c->c[1]<>2) then return; fi;
 els:=Filtered([1..Length(L)],i->IsElementaryAbelian(L[i]));
 join:=B;
 for i in els do join:=ClosureGroup(join,L[i]); od;
 for c in Set(Last(lab)) do
   if Number(Last(lab),t->t=c)<>2 then continue; fi;
   atoms:=Filtered(els,i->lab[i]=[c]);
   for idx in atoms do
     Q:=L[idx];
     if not IsNormal(G,Q) or not IsSubgroup(Centre(G),c[2]) then continue; fi;
     if Length(atoms)>1 then ct[6]:=ct[6]+1; fi;
     p:=First(Elements(Q),x->not x in B);
     for x in Elements(G) do
       Assert(0,Comm(p,x) in B and Comm(p,x^2)=Comm(Comm(p,x),x));
       for y in GeneratorsOfGroup(H) do
         Assert(0,Comm(p,(x*y)^2)=Comm(p,x^2));
       od;
     od;
     ct[2]:=ct[2]+1;
   od;
   for i in atoms do
     R:=D[i]; Q:=L[i]; if Centre(R)<>Q then continue; fi;
     # D interval [Q,R] with c removed; R replaces the top.
     if Number(Last(lab),t->t=c)<>2 then continue; fi;
     ct[3]:=ct[3]+1;
     ids:=Filtered([1..Length(L)],k->IsSubgroup(R,L[k]) and IsSubgroup(L[k],Q));
     for k in els do
       u:=ClosureGroup(Intersection(R,L[k]),Q); r:=Position(L,u);
       Assert(0,r in ids and IsElementaryAbelian(u));
       for z in Set(Last(lab)) do
         if z<>c then Assert(0,Number(lab[k],t->t=z)=Number(lab[r],t->t=z)); fi;
       od;
       ct[4]:=ct[4]+1;
     od;
     Assert(0,(Number(lab[Position(L,join)],t->t=c)=1)=IsSubgroup(R,join));
     if not IsSubgroup(R,L[k]) then
       ext:=Filtered(els,j->not IsSubgroup(R,L[j]));
       for j in ext do
         Assert(0,not IsSubgroup(R,Intersection(L[k],L[j])));
         ct[8]:=ct[8]+1;
       od;
     fi;
     for z in Set(Last(lab)) do
       if z=c then continue; fi;
       for j in ids do
         if not j in els or Length(lab[j])<>2 or not z in lab[j] then continue; fi;
         for k in els do
           if c in lab[k] or not z in lab[k] then continue; fi;
           if not z in lab[Position(L,Intersection(L[j],ClosureGroup(L[k],Q)))] then continue; fi;
           u:=Intersection(L[j],L[k]); rr:=Position(L,u);
           Assert(0,lab[rr]=[z] and ClosureGroup(u,Q)=L[j]);
           ct[5]:=ct[5]+1;
           if Number(lab[Position(L,join)],t->t=z)>1 then ct[7]:=ct[7]+1; fi;
         od;
       od;
     od;
   od;
 od;
end;;
cc9:=[0,0,0,0,0,0,0,0];;
for nn9 in [8,16,32,64,128] do
 for ii9 in [1..NrSmallGroups(nn9)] do
   if nn9=128 and ii9 mod 37<>1 then continue; fi;
   Col9(SmallGroup(nn9,ii9),cc9);
 od;
od;
for ii9 in [6,7] do Col9(DirectProduct(SmallGroup(32,ii9),DihedralGroup(8)),cc9); od;
Col9(DirectProduct(DihedralGroup(8),DihedralGroup(8)),cc9);;
Print("CD groups, normal atoms, intervals, projections, lifts, multi-atoms, paired lifts, exterior meets: ",cc9,"\n");

# Check the label-intersection dichotomy in binary spaces using actual
# subgroup generation for the central elementary case.
CheckLabels9:=function()
 local G,g,Z,L,J,M,v,a,lines,H,i,j,b,q,cnt;
 G:=ElementaryAbelianGroup(32); g:=GeneratorsOfGroup(G);
 Z:=Subgroup(G,g{[1,2]}); lines:=[g[1]*g[2],g[1],g[2]]; cnt:=[0,0,0];
 for L in AllSubgroups(G) do
   M:=ClosureGroup(L,lines[1]);
   for a in Elements(G) do
     if IsOne(a) then continue; fi;
     J:=ClosureGroup(L,a); H:=List(lines,s->ClosureGroup(J,s));
     if Size(J)<>Size(M) or Length(Set(H,Size))<>1 then continue; fi;
     if Size(Intersection(J,Z))>1 then
       Assert(0,J=M and ForAll(H,x->x=J)); cnt[1]:=cnt[1]+1;
     else
       Assert(0,Intersection(M,Z)=Group(lines[1]) and not a in M);
       cnt[2]:=cnt[2]+1;
       for b in Elements(M) do
         if b=lines[1] then continue; fi;
         # Test the small-case collision for b lying in the old subgroup.
         if b in L then
           Assert(0,ForAll(lines,q->not q*b in J));
           cnt[3]:=cnt[3]+1;
         fi;
       od;
     fi;
   od;
 od;
 Print("Label collapse, disjointness, forbidden small incidences: ",cnt,"\n");
end;;
CheckLabels9();;

# Every GL(4,2) row map exits the hyperplane when started outside it:
# here the source row is e4; the test is applied only after taking one step.
Exit9:=function()
 local G,vec,m,x,k,n;
 G:=GL(4,2); vec:=IdentityMat(4,GF(2))[4]; n:=[0,0,0,0];
 for m in G do
   x:=vec; k:=0;
   repeat x:=x*m; k:=k+1; until not IsZero(x[4]) or k>4;
   Assert(0,k<=4); n[k]:=n[k]+1;
 od;
 Print("First exit times for all GL(4,2) identifications: ",n,"\n");
end;;
Exit9();;

# A paired-colour model, not a witness. Each D8 block contributes two
# complementary elementary directions. Rotate through the common interval.
Flags9:=function(r)
 local D,G,emb,a,b,s,M,N,A,E,B,C,F,L,V,f,gens,rot,i,x,y,tested,
       p,q,good;
 D:=DihedralGroup(8); G:=DirectProduct(List([0..r],i->D));
 p:=First(Elements(D),g->Order(g)=2 and not g in Centre(D));
 q:=First(Elements(D),g->Order(g)=2 and not Comm(g,p)=One(D));
 emb:=List([1..r+1],i->Embedding(G,i));
 a:=List(emb,h->Image(h,p)); b:=List(emb,h->Image(h,q));
 s:=List([1..r+1],i->Comm(a[i],b[i]));
 C:=Subgroup(G,Concatenation(s,[b[r+1]]));
 B:=Subgroup(G,Concatenation(s,[a[1]]));
 E:=ClosureGroup(C,B);
 M:=Subgroup(G,Concatenation(s,a{[1..r]},b));
 N:=Subgroup(G,Concatenation(s,a,b{[2..r+1]})); A:=Intersection(M,N);
 gens:=Concatenation(s,a{[1..r]},b);
 rot:=Concatenation(s{[2..r+1]},[s[1]],a{[2..r+1]},b{[2..r+1]},[a[1]]);
 f:=GroupHomomorphismByImages(M,N,gens,rot);
 Assert(0,IsBijective(f) and Centre(A)=E and Centre(M)=C and Centre(N)=B);
 for i in [2..r] do
   for x in [a[i],b[i]] do
     Assert(0,Index(M,Centralizer(M,x))=2 and Index(N,Centralizer(N,x))=2);
     Assert(0,not x in E and Comm(x,a[i]*b[i])=s[i]);
     Assert(0,Index(G,Centralizer(G,x))=2 and Centre(G)=Intersection(C,B));
   od;
 od;
 F:=[C]; L:=[B];
 for i in [1..r] do
   Add(F,ClosureGroup(Last(F),a[i]));
   Add(L,ClosureGroup(Last(L),a[i+1]));
   Assert(0,Image(f,Last(F))=Last(L) and IsElementaryAbelian(Last(F)));
   if i<r then Assert(0,ClosureGroup(Last(L),E)=ClosureGroup(Last(F),a[i+1])); fi;
 od;
 good:=function(x)
   local j;
   return ForAll([2..r+1],j->Size(Centralizer(F[j],x))>Size(Centralizer(F[j-1],x)));
 end;
 tested:=0;
 for x in Elements(A) do
   if not IsOne(x^2) or not good(x) then continue; fi;
   y:=Image(f,x);
   V:=Difference(Elements(Centralizer(Last(L),y)),Elements(L[r]));
   Assert(0,Length(V)>0);
   if not y in A then y:=y*V[1]; fi;
   Assert(0,y in A and IsOne(y^2) and good(y));
   tested:=tested+1;
 od;
 Print("Paired path length ",r,", good involutions (incl. 1): ",tested,"\n");
end;;
for ii9 in [1..3] do Flags9(ii9); od;
QUIT;
