LODD4_HBMAX := 27;;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g23/Lodd4_scan.g");;
Read(Concatenation(LODD4_DIR,"/g22/Lpg3_ids.g"));;

DirectRho := function(P)
  local phi,p,K,q,V,g,x,vals,imgs,j;
  phi := FrattiniSubgroup(P);
  p := PrimePGroup(P);
  K := Filtered(Elements(Center(phi)),x->x^p=One(P));
  q := NaturalHomomorphismByNormalSubgroup(P,phi);
  V := Image(q);
  vals := [];
  for x in Elements(V) do
    if IsOne(x) then continue; fi;
    g := PreImagesRepresentative(q,x);
    imgs := K;
    for j in [1..p-1] do imgs := Set(imgs,k->Comm(k,g)); od;
    Add(vals,LogInt(Length(imgs),p));
  od;
  return Collected(vals);
end;;

for pair in [[729,56],[729,57],[2187,131],[2187,144],[2187,145],[2187,146],[2187,158],[729,90],[729,31]] do
  P := SmallGroup(pair[1],pair[2]);;
  D := Lodd4Data(P);;
  vals := DirectRho(P);;
  if not D.ok or D.rhomin<>vals[1][1] then ScreenFail("rho/h"); fi;
  Print(pair," |Aut|=",Size(AutomorphismGroup(P))," [h,r,hb]=", [D.h,D.r,D.hb], " direct rho=", vals,"\n");
od;

orig := First(LPG3_IDS,x->x[1]=729)[2];;
all3 := [];;
for j in [1..NrSmallGroups(729)] do
  P := SmallGroup(729,j);
  nA := Size(AutomorphismGroup(P));
  if nA=3^LogInt(nA,3) then Add(all3,j); fi;
od;
Print("Complete 729 list ",all3," missing=",Difference(all3,orig),"\n");
ids7 := [18,24,28,30,32,46,47,48,49,50,51,55,56,57,61,62,63,68,70,72,74,75,77,89,119,163,164,165,167,169,170,171,172,176,186,198,215,219,223,227];;
for pair in [[729,all3],[2187,ids7]] do
  good := []; orders := [];
  for j in pair[2] do
    P := SmallGroup(pair[1],j);
    A := AutSucc(P);
    R := Lodd4Setup(A);
    if R.p<>3 or not IsPGroup(A) then ScreenFail("bad source"); fi;
    if R.SinPhi then Add(good,j); fi;
    if not ForAny(Lodd4Vecs(R),v->Lodd4Rho(R,v)=0) or Lodd4H(R)<R.r then ScreenFail("successor"); fi;
    Add(orders,LogInt(Size(A),3));
    if (pair[1]=729 and not j in orig) or (pair[1]=2187 and Size(A)=3^9) then
      Print("Exception ",[pair[1],j]," |Aut|=",Size(A)," S in Phi=",R.SinPhi," h=",Lodd4H(R)," r=",R.r,"\n");
    fi;
  od;
  Print("Successors ",pair[1]," certified=",Length(orders)," log orders=",Collected(orders)," S in Phi=",good,"\n");
od;

ids5 := Filtered([1..NrSmallGroups(3125)],function(j)
  local Q;
  Q := SmallGroup(3125,j);
  return not IsAbelian(Q) and IsSubgroup(FrattiniSubgroup(Q),Omega(Center(Q),5));
end);;
for pair in [[729,orig],[2187,ids7],[3125,ids5]] do
  stats := []; mixed := [];
  for j in pair[2] do
    P := SmallGroup(pair[1],j);
    C := Lodd4Construct(P);
    if C.constructed and not C.ok then ScreenFail("construction"); fi;
    Add(stats,[C.t,C.constructed]);
    if C.t>0 and C.constructed then Add(mixed,j); fi;
    if j=41 and pair[1]=729 then
      ea := Filtered(List(ConjugacyClassesSubgroups(P),Representative),IsElementaryAbelian);
      mx := Maximum(List(ea,Size));
      q := NaturalHomomorphismByNormalSubgroup(P,FrattiniSubgroup(P));
      Print("729.41 independent maximum size=",mx," projection sizes=",Set(Filtered(ea,m->Size(m)=mx),m->Size(Image(q,m))),"\n");
    fi;
  od;
  Print("Source ",pair[1]," counts [[t,constructed],count]=",Collected(stats)," mixed=",mixed,"\n");
od;
for j in [3..6] do Lodd4Scan(3,j,1,NrSmallGroups(3^j)); od;
Lodd4Scan(3,7,1,160);
for j in [3..5] do Lodd4Scan(5,j,1,NrSmallGroups(5^j)); od;
for j in [3..4] do Lodd4Scan(7,j,1,NrSmallGroups(7^j)); od;
ScreenPass();
