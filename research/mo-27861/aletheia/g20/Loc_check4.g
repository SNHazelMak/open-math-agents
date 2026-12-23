Read("../screenlib.g");;
ScreenSelfTest();
LocPC := function(p,k,b)
  local f,g,col,t,i,j;
  f:=FreeGroup(IsSyllableWordsFamily,b+k);
  g:=GeneratorsOfGroup(f);
  col:=SingleCollector(f,List(g,x->p));
  for i in [1..b+k-1] do
    if i=b then SetPower(col,i,g[b+k]); else SetPower(col,i,g[i+1]); fi;
  od;
  for i in [1..b] do
    for j in [b+1..b+k] do
      t:=PowerModInt(1+p,p^(i-1),p^(b+k-j+1));
      SetConjugate(col,j,i,Product([j..b+k],r->g[r]^(QuoInt(t,p^(r-j)) mod p)));
    od;
  od;
  return GroupByRws(col);
end;;
for p in [3,5,7] do
  for pair in [[4,4],[4,5],[5,5],[5,6],[6,6],[3,3],[3,4],[3,5]] do
    k:=pair[1]; b:=pair[2];
    P:=LocPC(p,k,b);
    if Size(P)<>p^(b+k) or Exponent(Centre(P))<>p^(b-k+2) then Error("presentation"); fi;
    A:=AutSucc(P);;
    if Size(A)<>p^(b+k+1) then Error("aut order",p,k,b,Size(A)); fi;
    Print([p,k,b]," |P|,|A| ",Size(P)," ",Size(A)," ZA=",AbelianInvariants(Centre(A)),
      " Aab=",AbelianInvariants(A)," DA=",AbelianInvariants(Intersection(DerivedSubgroup(A),Centre(A))),"\n");
    B:=AutomorphismGroup(A);;
    Print(" |B| ",Size(B)," second_same_prime ",Set(FactorsInt(Size(B)))=[p],"\n");
    if Set(FactorsInt(Size(B)))=[p] then
      Bpc:=Image(IsomorphismPcGroup(B));;
      Print(" ZB=",AbelianInvariants(Centre(Bpc))," Bab=",AbelianInvariants(Bpc),
        " class=",NilpotencyClassOfGroup(Bpc),"\n");
    fi;
  od;
od;
Print("CHECK 4 END\n");
QUIT_GAP(0);
