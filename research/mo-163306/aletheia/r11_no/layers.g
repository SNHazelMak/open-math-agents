SizeScreen([3000,24]);;
LoadPackage("smallgrp");;
# Local versions of the one-kernel arguments, independent of the ambient order.
Layers11:=function(n,cap)
  local i,G,H,A,K,Z,T,L,D,d,u,t,x,y,f,b,g,r,s,U,c,ct,start,e,Q,B,gens;
  start:=Runtime(); ct:=List([1..10],i->0);
  for i in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break; fi;
    G:=SmallGroup(n,i); H:=DerivedSubgroup(G); ct[1]:=ct[1]+1;
    if Size(H)<4 or not IsAbelian(H) then continue; fi;
    A:=FrattiniSubgroup(G); K:=ClosureGroup(FrattiniSubgroup(H),CommutatorSubgroup(H,G));
    if not IsElementaryAbelian(K) or not IsSubgroup(Centre(G),K) then continue; fi;
    ct[2]:=ct[2]+1;
    if not IsSubgroup(Centralizer(G,H),A) then Error("commutation does not kill squares"); fi;
    Z:=Subgroup(G,Filtered(Elements(H),h->Order(h)<=2 and h in Centre(G)));
    if Index(H,Z)=2 then
      ct[3]:=ct[3]+1;
      f:=First(Elements(H),h->not h in Z);
      if ClosureGroup(CommutatorSubgroup(Subgroup(G,[f]),G),f^2)<>K then Error("rank-one span"); fi;
      for x in Elements(G) do
        for y in GeneratorsOfGroup(G) do
          if Comm(x,y) in Z then continue; fi;
          ct[4]:=ct[4]+1;
          if Comm(x^2,y)<>f^2*Comm(f,x) then Error("rank-one square"); fi;
        od;
      od;
    fi;
    if not IsElementaryAbelian(H) then continue; fi;
    T:=Centralizer(G,H);
    if Index(G,T)=2 then
      ct[5]:=ct[5]+1;
      for g in Filtered(Elements(G),g->not g in T and g^2 in Centre(G)) do
        for x in GeneratorsOfGroup(G) do
          if not Comm(g,x) in Centre(G) then Error("fixed commutator"); fi;
          ct[6]:=ct[6]+1;
        od;
      od;
    fi;
    if Maximum(AbelianInvariants(G))<>4 or Number(AbelianInvariants(G),i->i=4)<>1 then continue; fi;
    L:=Subgroup(G,Filtered(Elements(G),x->x^2 in H));
    if not IsSubgroup(Z,DerivedSubgroup(L)) then continue; fi;
    ct[7]:=ct[7]+1;
    t:=First(Elements(G),x->not x in L);
    gens:=GeneratorsOfGroup(L);
    for d in gens do
      f:=Comm(d,t);
      if Comm(f,d)<>Comm(d^2,t) then Error("diagonal"); fi;
      for e in gens do
        if Comm(f,e)<>Comm(Comm(e,t),d) then Error("symmetry"); fi;
      od;
    od;
    if IsSubgroup(Z,FrattiniSubgroup(L)) and Index(H,Z)=2 then
      if T<>L then Error("rank-one alternating"); fi;
      ct[8]:=ct[8]+1;
    fi;
    if Size(H)=4 and Size(Z)=2 then
      for g in Filtered(Elements(G),x->Order(x)=2) do
        x:=Comm(t,g);
        if Comm(Comm(x,t),g)<>One(G) then Error("diagonal inversion"); fi;
        ct[9]:=ct[9]+1;
      od;
    fi;
    if Size(K)=2 and Size(H)=8 and Index(G,T)=2 then
      if Number(RightTransversal(H,K),x->x in Centre(G))<>2 then Error("one central line"); fi;
      ct[10]:=ct[10]+1;
    fi;
  od;
  Print("order=",n," counts=",ct," ms=",Runtime()-start,"\n");
end;;
Layers11(32,10000);
Layers11(64,25000);
Layers11(128,75000);
Layers11(256,60000);
Print("DONE layers\n");
QUIT;
