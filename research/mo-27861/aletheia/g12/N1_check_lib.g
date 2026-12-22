# N1 library: the relative automorphism operator T on covers (P,N), P a finite p-group,
# N normal in P, Q = P/N.  T(P,N) = {(q,b) in Q x Aut(P) : b(N)=N, b induces c_q on Q},
# with new kernel R = {(1,b)} (automorphisms inducing the identity on P/N).
# Realised as a permutation group on |P|+|Q| points: Aut(P) acting on the elements of P and
# Q acting on itself by right multiplication.  GAP convention c_x(g) = g^x = x^-1 g x,
# so x -> c_x and q -> (right multiplication by q) are both homomorphisms.

N1Omega1Rank:=function(C)
  return Length(AbelianInvariants(Omega(C,PrimePGroup(C),1)));
end;;

# Necessary conditions proved in O5 (sections 2 and 4) for a member (P,N), N<>1,
# of a periodic orbit of a shared-prime component:
#   (f1) rank Omega_1(Z(P) cap N) >= d(Q)  ;  (f2) Z(P) maps onto Z(Q).
N1NodeOK:=function(P,N)
  local hom,Q,C;
  if Size(N)=1 then return true; fi;
  hom:=NaturalHomomorphismByNormalSubgroup(P,N); Q:=ImagesSource(hom);
  C:=Intersection(Centre(P),N);
  if Size(C)=1 then return false; fi;
  if N1Omega1Rank(C) < RankPGroup(Q) then return false; fi;
  if Size(Image(hom,Centre(P))) <> Size(Centre(Q)) then return false; fi;
  return true;
end;;

N1Step:=function(P,N)
  local A,S,hom,Q,qen,act,ah,R,en,np,nq,pa,qp,gens,Rg,T,RT,iso,x;
  A:=AutomorphismGroup(P);
  S:=Stabilizer(A,N,function(U,a) return Image(a,U); end);
  hom:=NaturalHomomorphismByNormalSubgroup(P,N); Q:=ImagesSource(hom);
  qen:=AsSSortedList(Q);
  act:=function(q,a) return Image(hom,Image(a,PreImagesRepresentative(hom,q))); end;
  ah:=ActionHomomorphism(S,qen,act);
  R:=Kernel(ah);
  if Size(R)>1 and not IsPrimePowerInt(Size(R)) then
    return rec(status:="dead",sizeR:=Size(R));
  fi;
  if Size(R)>1 and PrimePGroup(R)<>PrimePGroup(P) then
    return rec(status:="dead",sizeR:=Size(R));
  fi;
  en:=Enumerator(P); np:=Size(P); nq:=Size(Q);
  pa:=a->PermList(List([1..np],k->Position(en,Image(a,en[k]))));
  qp:=q->PermList(Concatenation([1..np],List([1..nq],k->np+PositionSorted(qen,qen[k]*q))));
  Rg:=List(GeneratorsOfGroup(R),pa);
  gens:=ShallowCopy(Rg);
  for x in GeneratorsOfGroup(P) do
    Add(gens,pa(ConjugatorAutomorphism(P,x))*qp(Image(hom,x)));
  od;
  T:=Group(gens);
  RT:=Subgroup(T,Rg);
  if Size(T)<>nq*Size(R) or Size(RT)<>Size(R) then Error("order mismatch"); fi;
  iso:=IsomorphismPcGroup(T);
  return rec(status:="ok",P:=ImagesSource(iso),N:=Image(iso,RT));
end;;

N1Key:=function(P,N)
  local k;
  k:=[Size(P),Size(N),AbelianInvariants(Centre(P)),AbelianInvariants(Intersection(Centre(P),N))];
  if IdGroupsAvailable(Size(P)) and Size(P)<>512 then Add(k,IdGroup(P)); fi;
  if IdGroupsAvailable(Size(N)) then Add(k,IdGroup(N)); fi;
  return k;
end;;

# Follow the T-orbit of (P,N).  Returns a record with the fate of the orbit.
N1Orbit:=function(P,N,cap,depth)
  local keys,k,j,s;
  keys:=[];
  for j in [0..depth] do
    if not N1NodeOK(P,N) then return rec(fate:="node",level:=j,keys:=keys); fi;
    k:=N1Key(P,N);
    if k in keys then return rec(fate:="repeat",level:=j,keys:=Concatenation(keys,[k])); fi;
    Add(keys,k);
    if j=depth then break; fi;
    if Size(P)>cap then return rec(fate:="big",level:=j,keys:=keys); fi;
    s:=N1Step(P,N);
    if s.status="dead" then return rec(fate:="dead",level:=j,sizeR:=s.sizeR,keys:=keys); fi;
    P:=s.P; N:=s.N;
  od;
  return rec(fate:="depth",level:=depth,keys:=keys);
end;;
