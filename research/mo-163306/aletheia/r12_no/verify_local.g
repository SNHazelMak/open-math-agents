SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# L19 / transfer table: evaluate both sides in the abelianization.
even12:=function(t)
  local Y,Z,E,T,gs,ct,eq,vals,x;
  Y:=AbelianGroup(t); gs:=GeneratorsOfGroup(Y);
  E:=Subgroup(Y,Filtered(AsList(Y),x->x^2=One(Y)));
  ct:=0; eq:=0; vals:=[];
  for Z in Filtered(AllSubgroups(Y),x->Index(Y,x)=4 and IsCyclic(Y/x)) do
    x:=First(gs,g->not g^2 in Z);
    T:=ClosureGroup(Z,Group(x^2));
    AddSet(vals,[Size(E),Size(T),Size(Intersection(E,T)),AbelianInvariants(Z)]);
    ct:=ct+1; if E=T then eq:=eq+1; fi;
  od;
  Print("L19 ",t,": [cyclic kernels, equal] ",[ct,eq]," [E0,even,meet,Z type] ",vals,"\n");
end;;
even12([4,2,2,2,2]); even12([4,4,2,2]);

# An order-256 split plane with the O3 abelianization, not a witness.
plane12:=function()
  local Y,b,T,d,e,f,X,P,N,V,G,D,t,s,gs,E;
  Y:=AbelianGroup(IsPcGroup,[4,4,2,2]);
  b:=MinimalGeneratingSet(Y); T:=Filtered(b,g->Order(g)=4);
  if Length(T)<>2 then Error("unexpected basis"); fi;
  t:=T[1]; d:=T[2]; e:=First(b,g->Order(g)=2);
  f:=First(b,g->Order(g)=2 and g<>e); b:=[t,d,e,f];
  X:=Group(List([e,f],a->GroupHomomorphismByImages(Y,Y,b,[t,d*a,e,f])));
  P:=SemidirectProduct(X,Y); N:=Image(Embedding(P,2));
  V:=Image(Embedding(P,1)); D:=Image(Embedding(P,2),Group(d,e,f));
  t:=Image(Embedding(P,2),t); gs:=List(Filtered(AsList(V),v->v<>One(P)),v->ClosureGroup(N,v));
  E:=function(G) return Number(AsList(G),u->u^2 in DerivedSubgroup(G)); end;
  Print("split plane [|P|, |V|, Gi ids, E0(N), even, E0(Gi), even Gi] ",
     [Size(P),Size(V),List(gs,IdGroup),E(N),Size(ClosureGroup(D,t^2)),List(gs,E),
       List(Filtered(AsList(V),v->v<>One(P)),v->Size(ClosureGroup(ClosureGroup(D,t^2),v)))],"\n");
end;;
plane12();

# T34: possible large abelian sections with d(H)=2 under B7.
sections12:=function(n)
  local H,J,Q,v,tot,el,ids,nonab;
  tot:=0; el:=0; ids:=[]; nonab:=[];
  for v in [1..NrSmallGroups(n)] do
    H:=SmallGroup(n,v);
    if RankPGroup(H)<>2 or IsCyclic(FrattiniSubgroup(H)) then continue; fi;
    for J in NormalSubgroups(H) do
      if Size(J)=1 or Index(H,J)<8 or not IsSubgroup(J,DerivedSubgroup(H)) then continue; fi;
      Q:=H/J; tot:=tot+1;
      AddSet(ids,AbelianInvariants(Q));
      if IsElementaryAbelian(Q) then el:=el+1; fi;
      if n=16 and not IsAbelian(H) then
        AddSet(nonab,[v,DerivedSubgroup(H)=J]);
      fi;
    od;
  od;
  Print("T34 ",n," [sections, elementary, types, nonabelian H of order 16 with H'=J] ",
        [tot,el,ids,nonab],"\n");
end;;
sections12(16); sections12(32); sections12(64);

# Row 6: L23 needs existence, not an arbitrary choice.
lin12:=function()
  local k,p,q,T,l,E;
  k:=GF(2); p:=NullMat(5,5,k); q:=NullMat(5,5,k);
  p[1][2]:=One(k); q[1][3]:=One(k);
  T:=[p,q,p+q]; l:=One(GL(5,2))[2];
  E:=Filtered(AsList(k^5),e->IsZero(e[5]));
  Print("L23 row 6 [ranks,L,S,pq] ",[List(T,RankMat),RankMat(Concatenation(p,q)),
    RankMat(Concatenation(E*p,E*q)),RankMat(p*q)]," good d by v ",
    List(T,m->Number(E,e->not IsZero(e*m*l)))," good v by d ",
    Collected(List(E,e->Number(T,m->not IsZero(e*m*l)))),"\n");
end;;
lin12();

# L9: a zero sum of functionals does not by itself force zero tensors.
tensor12:=function()
  local a,k,p,b,c,weak,strong;
  weak:=0; strong:=0; a:=[[1,0],[0,1],[1,1]]*Z(2);
  for k in Tuples([0,1],3) do for p in Tuples([0,1],3) do
    b:=List([1..3],i->k[i]*p[i]*a[i]);
    if IsZero(Sum(b)) and ForAny(b,u->not IsZero(u)) then
      weak:=weak+1;
      if Sum(p) mod 2=0 then strong:=strong+1; fi;
    fi;
  od;od;
  Print("L9 nonzero zero-sum tensors [without,with additivity of p] ",[weak,strong],"\n");
end;;
tensor12();
Print("LOCAL DONE\n");
QUIT;
