LoadPackage("autpgrp");;
SizeScreen([180,40]);;
CheckC5 := function(a)
  local n,q,x,y,t,groups,orders,H,A,G,T,split,C,Z,D,r,s;
  n:=2^a; q:=n/4;
  A:=AbelianGroup(IsPcGroup,[n,2]); x:=A.1; y:=A.2;
  T:=CyclicGroup(IsPcGroup,2);
  split:=function(B,gens,images)
    local u;
    u:=GroupHomomorphismByImages(B,B,gens,images);
    return SemidirectProduct(T,GroupHomomorphismByImages(T,Group(u),[T.1],[u]),B);
  end;
  C:=CyclicGroup(IsPcGroup,2*n); t:=C.1;
  # Three split stabilizer survivors, followed by a nonsplit modular control.
  groups:=[split(A,[x,y],[x*y,y]),split(A,[x,y],[x,x^(2*q)*y]),
           split(A,[x,y],[x^(q+1)*y,x^(2*q)*y]),split(C,[t],[t^(1+n)])];
  if not ForAll(groups,G->Size(G)=4*n) then Error("bad presentation"); fi;
  orders:=List(groups,G->Size(AutomorphismGroup(G)));
  if orders[1]<=4*n or orders[2]<=4*n or orders[3]<>4*n or orders[4]<>4*n then
    Error("unexpected automorphism order");
  fi;
  H:=Image(IsomorphismPcGroup(AutomorphismGroup(groups[3])));
  # Exhibit a dihedral subgroup, with derived group split off the centre.
  Z:=Centre(H); D:=DerivedSubgroup(H);
  r:=First(Elements(H),h->Order(h)=2 and not h in Z);
  s:=First(Elements(H),h->Order(h)=2 and r*h<>h*r);
  if Size(D)<>2 or not IsSubgroup(Z,D) or IsSubgroup(FrattiniSubgroup(Z),D)
     or AbelianInvariants(Z/D)<>[2,q] or Size(Group(r,s))<>8 or
     Size(Intersection(Group(r,s),Z))<>2 or NilpotencyClassOfGroup(groups[3])<>3 or
     Size(AutomorphismGroup(H))<>1024*q then Error("wrong C4 image"); fi;
  G:=groups[4]; A:=First(MaximalSubgroups(G),K->IsAbelian(K) and AbelianInvariants(K)=[2,n]);
  if A=fail or ForAny(Elements(G),g->not g in A and Order(g)=2) then
    Error("nonsplit control failed");
  fi;
  Print("a=",a," order=",4*n," Aut orders=",orders," C4 isomorphism=true Aut2=",
        Size(AutomorphismGroup(H))," nonsplit verified\n");
end;;
for a in [4,7,8,9,10] do CheckC5(a); od;
Print("VERIFIER PASS\n");
QUIT;
