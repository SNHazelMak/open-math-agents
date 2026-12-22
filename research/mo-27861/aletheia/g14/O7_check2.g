# Refine the orbit bound on the short list produced by O7_check.g.
SizeScreen([256,100]);;
O7test := function(n,i,z,m,q)
  local I,Z,S,M,ep,K,T,c,b,a,x,j,inv,good,profile;
  I := SmallGroup(n,i);
  Z := AbelianGroup(z);
  ep := SchuMu(I,2);
  S := Source(ep); M := Kernel(ep);
  if IdGroup(S/M)<>[n,i] or not IsCentral(S,M) or not IsSubgroup(DerivedSubgroup(S),M) or
      AbelianInvariants(M) <> AbelianInvariantsMultiplier(I) then Error("cover"); fi;
  if q<>Size(AutomorphismGroup(I))*Size(AutomorphismGroup(Z)) then Error("q"); fi;
  c := 0; b := 0; good := []; profile := [];
  for K in AllSubgroups(M) do
    inv := SortedList(AbelianInvariants(M/K));
    a := 1;
    for j in [1..Length(inv)] do
      x := inv[Length(inv)-j+1];
      a := a*(Number(AsList(Z),y->y^x=One(Z))-2^(j-1)*Number(AsList(Z),y->y^(x/2)=One(Z)));
      if a=0 then break; fi;
    od;
    c := c+a;
    if a=0 then continue; fi;
    T := S/K;
    if Size(Centre(T))=Size(M)/Size(K) then
      b := b+a; Add(good,inv);
      AddSet(profile,[Lcm(Exponent(T),Exponent(Z)),Size(LowerCentralSeries(T)[3])]);
    fi;
  od;
  if m<>c then Error("wrong count"); fi;
  Print(n," ",i," ",JoinStringsWithSeparator(List(z,String),",")," ",q," ",m," ",b," ",q=256*b," ",Collected(good)," ",profile,"\n");
  if q<256*b or (q=256*b and Length(profile)<2) then Error("unresolved"); fi;
end;;
O7rows := 0;; O7tested := 0;;
for O7line in SplitString(StringFile("O7_check_pairs.out"),"\r\n") do
  if O7line="" then continue; fi;
  O7rows := O7rows+1;
  O7v := SplitString(O7line," ");
  if Int(O7v[9])<256*Int(O7v[8]) then
    O7tested := O7tested+1;
    O7test(Int(O7v[1]),Int(O7v[2]),List(SplitString(O7v[3],","),Int),Int(O7v[8]),Int(O7v[9]));
  fi;
od;
if [O7rows,O7tested]<>[908,37] then Error("incomplete run"); fi;
Print("DONE pairs=",O7rows," refined=",O7tested," unresolved=0\n");
QUIT;
