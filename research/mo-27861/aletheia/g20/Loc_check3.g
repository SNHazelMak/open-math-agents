Read("../screenlib.g");;
ScreenSelfTest();
LocMeta := function(p,k,b)
  local F,x,y,H;
  F:=FreeGroup(2); x:=F.1; y:=F.2;
  H:=F/[y^(p^k), x^(p^b)/y^(p^(k-1)),Comm(y,x)/y^p];
  return Image(IsomorphismPcGroup(H));
end;;
for pair in [[3,3],[3,4],[3,5],[4,4],[4,5],[4,6],[5,5],[5,6],[6,6]] do
  k:=pair[1]; b:=pair[2];
  for p in [3,5,7] do
    P:=LocMeta(p,k,b);
    if Size(P)<>p^(b+k) then Error("presentation"); fi;
    A:=AutSucc(P);;
    if Size(A)<>p^(b+k+1) then Error("aut order",p,k,b,Size(A)); fi;
    Print([p,k,b]," |P|,|A| ",Size(P)," ",Size(A)," ZA=",AbelianInvariants(Centre(A)),
      " Aab=",AbelianInvariants(A)," DA=",AbelianInvariants(Intersection(DerivedSubgroup(A),Centre(A))),"\n");
    B:=AutomorphismGroup(A);;
    Print(" |B| ",Size(B)," p-part ",LogInt(Size(SylowSubgroup(B,p)),p),
       " second_same_prime ",Set(FactorsInt(Size(B)))=[p],"\n");
    if Set(FactorsInt(Size(B)))=[p] then
      Bpc:=Image(IsomorphismPcGroup(B));;
      Print(" ZB=",AbelianInvariants(Centre(Bpc))," Bab=",AbelianInvariants(Bpc),
        " class=",NilpotencyClassOfGroup(Bpc),"\n");
    fi;
  od;
od;
Print("CHECK 3 END\n");
QUIT_GAP(0);
