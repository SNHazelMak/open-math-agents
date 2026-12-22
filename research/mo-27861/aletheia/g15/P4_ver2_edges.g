# Count T as the kernel of the action on the quotient. Include split groups
# whose largest central and abelianisation exponents come from the split part.
SizeScreen([200,100]);;
V2T:=function(P)
  local A,ZP,Q,epi,act,zi,W,U,h,raised,sz,full;
  ZP:=Centre(P); zi:=AbelianInvariants(ZP); U:=AbelianInvariants(P);
  if Maximum(U)<Maximum(zi) then return [0,0,0]; fi;
  A:=AutomorphismGroup(P);
  epi:=NaturalHomomorphismByNormalSubgroup(P,ZP); Q:=Image(epi);
  act:=ActionHomomorphism(A,Elements(Q),
    function(q,a) return Image(epi,Image(a,PreImagesRepresentative(epi,q))); end);
  sz:=Size(A)/Size(Image(act));
  W:=SortedList(AbelianInvariants(Q)); W[Length(W)]:=Maximum(Maximum(W),Maximum(zi));
  h:=x->Product(zi,y->Gcd(x,y));
  raised:=Product(W,h); full:=Product(U,h);
  if sz<raised or sz>full then Error("T bound failed"); fi;
  return [sz,raised,full];
end;;
cnt:=0;; eq:=0;; strict:=0;; split:=0;; high:=0;;
for N in [8,16,32,64] do
  for i in [1..NrSmallGroups(N)] do
    G:=SmallGroup(N,i); if IsAbelian(G) then continue; fi;
    tr:=V2T(G);
    if tr[1]<>0 then
      cnt:=cnt+1;
      if tr[1]=tr[2] then eq:=eq+1; fi;
      if tr[1]<tr[3] then strict:=strict+1; fi;
    fi;
    if N<=32 then
      for r in [2,4,8] do
        tr:=V2T(DirectProduct(G,CyclicGroup(r)));
        if tr[1]=0 then continue; fi;
        split:=split+1;
        if r>Maximum(AbelianInvariants(G)) then high:=high+1; fi;
      od;
    fi;
  od;
od;
Print("Raised tests ",cnt," sharp ",eq," strictly below full ",strict," extra split ",split," strictly larger split exponent ",high,"\n");
# Exercise the order-256 endpoint and the unclaimed adjacent ID.
for i in [332,333] do
  G:=SmallGroup(256,i);
  Print("ID ",i," W=",AbelianInvariants(G)," ZI=",AbelianInvariants(Centre(G))," |Aut I|=",Size(AutomorphismGroup(G)),"\n");
od;
G:=SmallGroup(128,1090);;
Print("ID 1090 W=",AbelianInvariants(G)," ZI=",AbelianInvariants(Centre(G)),"\n");
Print("EDGE TESTS COMPLETE\n");
QUIT;
