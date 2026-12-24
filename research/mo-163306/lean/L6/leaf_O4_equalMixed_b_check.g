SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Single-line replacement; no global witness assumptions.
EMbReplacement:=function()
 local trials,n,i,G,N,W,w,a,all,inside,outside,A,Y,Q,x,z,ab,k;
 trials:=[0,0,0,0,0];
 for n in [8,16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   if n=64 and i mod 19<>0 then continue;fi;
   G:=SmallGroup(n,i);
   if IsAbelian(G) then continue;fi;
   ab:=Filtered(AllSubgroups(G),IsAbelian);
   for N in MaximalSubgroups(G) do
    W:=Omega(Centre(N),2,1);
    w:=First(AsList(W),y->not y in Centre(G));
    if w=fail then continue;fi;
    for k in Set(ab,A->Size(Agemo(A,2,1))) do
    all:=Filtered(ab,A->Size(Agemo(A,2,1))<=k);
    trials[1]:=trials[1]+1;
    a:=Maximum(List(Filtered(all,A->IsSubgroup(N,A)),Size));
    Assert(0,Maximum(List(all,Size))=a);
    inside:=Filtered(all,A->Size(A)=a and IsSubgroup(N,A));
    outside:=Filtered(all,A->Size(A)=a and not IsSubgroup(N,A));
    Q:=Omega(Intersection(inside),2,1);
    Assert(0,IsNormal(G,Q) and w in Q);
    if Length(outside)>0 then trials[2]:=trials[2]+1;fi;
    for A in outside do
     Y:=Intersection(A,N);
     Assert(0,ClosureGroup(Y,w) in inside);
     x:=First(AsList(A),y->not y in N);
     z:=Comm(w,x);
     Assert(0,Set(AsList(Q),q->Comm(q,x))=Set([One(G),z]));
     trials[3]:=trials[3]+1;
     if Size(Q)>Size(W) then trials[4]:=trials[4]+1;fi;
     if Order(x)>2 then trials[5]:=trials[5]+1;fi;
    od;
    od;
   od;
  od;
 od;
 Print("replacement: marking/bounds, exterior cases, exterior maximizers, Q>W, order>2: ",trials,"\n");
end;;
EMbReplacement();

# Binary action tests; generators written for a right action on row vectors.
# Test all four graph parities.
EMbAction:=function()
 local cases,n,id,e,h,t,D,N,M,gens,Q,Z,dm,dn,w,
       cm,cn,im,inN,fix,base,diff,NA,MA,ops,mode,flags,ds;
 cases:=[0,0,0,0,0,0];
 n:=7;id:=IdentityMat(n,GF(2));
 e:=function(i,j)
  local v;
  v:=NullMat(n,n,GF(2));v[i][j]:=One(GF(2));return v;
 end;
 h:=[id+e(3,1),id+e(3,2),id+e(3,1)+e(3,2)];
 Z:=VectorSpace(GF(2),id{[1,2]});
 w:=VectorSpace(GF(2),id{[1,2,3]});
 diff:=function(Q,g) return List(Basis(Q),v->v*(g-id));end;
 for mode in [1..4] do
  base:=[id+e(5,1),id+e(5,2),id+e(6,1),id+e(6,2),id+e(7,1),id+e(7,2)];
  if mode in [1,2] then t:=id+e(4,1)+e(5,3)+e(6,5);
  else t:=id+e(4,1)+e(5,4)+e(6,5);fi;
  if mode=2 then Append(base,[id+e(7,5),id+e(7,3),id+e(7,4)]);fi;
  if mode=4 then Add(base,id+e(7,3));fi;
  D:=Group(base);N:=ClosureGroup(D,t);
  Assert(0,IsNormal(N,D) and Index(N,D)=4);
  for flags in Tuples([0,1],3) do
   gens:=List([1..3],i->h[i]*t^(2*flags[i]));
   # If parity is not linear, t^2 belongs to the D-image in this model:
   # restrict the matrices tested here to the consistent parity patterns.
   if Sum(flags) mod 2<>0 then continue;fi;
   M:=Group(Concatenation(base,gens));
   Assert(0,IsNormal(M,D) and Index(M,D)=4);
   Q:=VectorSpace(GF(2),id);
   repeat
    cases[1]:=cases[1]+1;
    ops:=function(G)
     return Set(AsList(G),g->List(Basis(Q),q->q*g));
    end;
    im:=ops(M);inN:=ops(N);ds:=ops(D);
    Assert(0,Length(im)=4*Length(ds));
    if Length(im)<>Length(inN) then cases[2]:=cases[2]+1;break;fi;
    fix:=function(G)
     return Filtered(AsList(Q),q->ForAll(GeneratorsOfGroup(G),g->q*g=q));
    end;
    cm:=fix(M);cn:=fix(N);
    NA:=Filtered(inN,g->ForAll([1..Length(g)],i->g[i]-Basis(Q)[i] in cn));
    MA:=Filtered(im,g->ForAll([1..Length(g)],i->g[i]-Basis(Q)[i] in cm));
    if Length(NA)<>Length(MA) then cases[3]:=cases[3]+1;break;fi;
    cases[4]:=cases[4]+1;
    Assert(0,ForAny(NA,g->ForAny([1..Length(g)],i->not g[i]-Basis(Q)[i] in Z)));
    dm:=VectorSpace(GF(2),Concatenation(List(GeneratorsOfGroup(M),g->diff(Q,g))));
    dn:=VectorSpace(GF(2),Concatenation(List(GeneratorsOfGroup(N),g->diff(Q,g))));
    Assert(0,IsSubspace(dn,dm) and IsSubspace(dn,Z) and id[3] in dn);
    if dm<>dn then cases[5]:=cases[5]+1;break;fi;
    Assert(0,Dimension(dn)<Dimension(Q));
    Q:=dn;cases[6]:=cases[6]+1;
   until false;
  od;
 od;
 Print("actions: steps, order cuts, fixed-output cuts, W-R forced, span cuts, recursions: ",cases,"\n");
end;;
EMbAction();

# Check the common interior and the escaping-centre implication for N/D=C4.
EMbTorsion:=function()
 local stats,n,i,N,D,t,TN,TD,K,J,x;
 stats:=[0,0,0];
 t:=G->Subgroup(G,Filtered(AsList(G),x->IsOne(x^2)));
 for n in [8,16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   if n=64 and i mod 5<>0 then continue;fi;
   N:=SmallGroup(n,i);TN:=t(N);J:=Omega(Centre(TN),2,1);
   for D in NormalSubgroups(N) do
    if Index(N,D)<>4 or IsSubgroup(D,FrattiniSubgroup(N)) then continue;fi;
    TD:=t(D);K:=Omega(Centre(TD),2,1);
    stats[1]:=stats[1]+1;
    Assert(0,Intersection(J,D)=Intersection(K,Centralizer(N,TN)));
    if not IsSubgroup(D,TN) then stats[2]:=stats[2]+1;fi;
    if not IsSubgroup(D,J) then
     x:=First(AsList(J),x->not x in D);
     Assert(0,TN=ClosureGroup(TD,x) and J=ClosureGroup(K,x));
     stats[3]:=stats[3]+1;
    fi;
   od;
  od;
 od;
 Print("cyclic quotient: cases, exterior involutions, escaping centre: ",stats,"\n");
end;;
EMbTorsion();
QUIT;
