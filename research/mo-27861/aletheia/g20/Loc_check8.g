Read("../screenlib.g");;
ScreenSelfTest();
LocResidual := function(p,a,h,d,b,depth)
  local k,c,f,g,col,i,j,t,P,x,y,A,B,z;
  k:=a+h; c:=k-d;
  f:=FreeGroup(IsSyllableWordsFamily,b+k);
  g:=GeneratorsOfGroup(f);
  col:=SingleCollector(f,List(g,x->p));
  for i in [1..b+k-1] do
    if i=b then SetPower(col,i,g[b+c+1]); else SetPower(col,i,g[i+1]); fi;
  od;
  for i in [1..b] do
    for j in [b+1..b+k] do
      t:=PowerModInt(1+p^a,p^(i-1),p^(b+k-j+1));
      SetConjugate(col,j,i,Product([j..b+k],r->g[r]^(QuoInt(t,p^(r-j)) mod p)));
    od;
  od;
  P:=GroupByRws(col); x:=GeneratorsOfGroup(P)[1]; y:=GeneratorsOfGroup(P)[b+1];
  if Size(P)<>p^(b+k) or Order(x)<>p^(b+d) or Order(y)<>p^k or
     x^(p^b)<>y^(p^c) or y^x<>y^(1+p^a) then Error("presentation"); fi;
  A:=AutSucc(P);
  Print("case ",[p,a,h,d,b]," |P|=",Size(P)," expZP=",Exponent(Centre(P)),
        " |A|=",Size(A)," ZA=",AbelianInvariants(Centre(A)),
        " Aab=",AbelianInvariants(A),"\n");
  if depth=2 then
    B:=AutomorphismGroup(A);
    if IsPGroup(B) then z:=Centre(Image(IsomorphismPcGroup(B))); else z:=Centre(B); fi;
    Print("  |B|=",Size(B)," p-group=",Set(FactorsInt(Size(B)))=[p],
          " ZB=",AbelianInvariants(z),"\n");
  fi;
end;;
for v in [[2,3,2,4],[2,4,2,5]] do
  LocResidual(3,v[1],v[2],v[3],v[4],2);
od;
Print("CHECK 8 END\n");
QUIT_GAP(0);
