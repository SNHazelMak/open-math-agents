LoadPackage("autpgrp");;
SizeScreen([180,40]);;

VerifyC4 := function(m)
  local n,q,F,a,b,t,G,R,U,V,H,A,X,Y,x,y,w,phi,count,ids;
  n := 2^m; q := n/4;
  F := FreeGroup("a","b","t");
  a := F.1; b := F.2; t := F.3;
  G := F / [a^n,b^2,t^2,Comm(a,b),a^t/(a^(q+1)*b),b^t/(a^(2*q)*b)];
  phi := IsomorphismPcGroup(G);
  a := Image(phi,G.1); b := Image(phi,G.2); t := Image(phi,G.3);
  G := Image(phi);
  R := AutomorphismGroupPGroup(G);
  U := AutomorphismGroup(G);
  H := Image(IsomorphismPcGroup(U));
  V := AutomorphismGroup(H);
  ids := [];
  if m <= 6 then ids := [IdGroup(G),IdGroup(H)]; fi;
  Print("m=",m," ids=",ids," R.group identical to G: ",IsIdenticalObj(R.group,G),
        " |P,Aut,Aut2|=", [Size(G),Size(U),Size(V)],"\n");
  Print("  rank/class/derived/centre: ",List([G,H],K ->
        [RankPGroup(K),NilpotencyClassOfGroup(K),Size(DerivedSubgroup(K)),AbelianInvariants(Centre(K))]),
        " Aut=P? ",IsomorphismGroups(H,G)<>fail,"\n");
  # A = centralizer of P' is characteristic. The images of a and t
  # determine that of b by the defining relation for a^t.
  A := Centralizer(G,DerivedSubgroup(G));
  if A <> Group(a,b) then Error("wrong characteristic subgroup"); fi;
  X := Filtered(Elements(A),x -> Order(x)=n);
  Y := Filtered(Elements(G),y -> not y in A and Order(y)=2);
  count := 0;
  for x in X do
    for y in Y do
      w := x^y/x^(q+1);
      if w^2=One(G) and Comm(x,w)=One(G) and w^y=x^(2*q)*w
        and Size(Group(x,w,y))=Size(G) then count := count+1; fi;
    od;
  od;
  Print("  exhaustive image pairs ",Length(X)," x ",Length(Y),
        " -> ",count," automorphisms\n");
  if count<>Size(U) or Size(U)<>R.size or Size(V)=Size(G) or
    Size(DerivedSubgroup(H))=Size(DerivedSubgroup(G)) then Error("unexpected result"); fi;
end;;
for m in [4..8] do VerifyC4(m); od;
Print("DONE\n");
QUIT;
