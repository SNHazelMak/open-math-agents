SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Counting invariant: Q x C2^2 has twice as many solutions of x^2=1 as Q x C4.
CountSq1 := function(g)
  return Number(Elements(g), x -> x^2 = One(g));
end;;
nfails := 0;;
tested := 0;;
for n in [1,2,4,8,16,32] do
  for i in [1..NrSmallGroups(n)] do
    q := SmallGroup(n,i);
    a := DirectProduct(q, SmallGroup(4,2)); # C2^2
    b := DirectProduct(q, SmallGroup(4,1)); # C4
    tested := tested + 1;
    nq := CountSq1(q);
    iso := IsomorphismGroups(a,b);
    if CountSq1(a) <> 4*nq or CountSq1(b) <> 2*nq or iso <> fail then
      Print("COUNT FAIL ",n," ",i," sqA=",CountSq1(a)," sqB=",CountSq1(b)," nq=",nq," iso=",iso,"\n");
      nfails := nfails + 1;
    fi;
  od;
od;
Print("count tested=",tested," fails=",nfails,"\n");

# Algebraic core of Proposition 3:
# no group H with abelian normal E, H/E cyclic of order 4, C_H(E)=E,
# and H' central of exponent 2.
# Also record how often the centralizer hypothesis is the only obstruction.
coreFail := 0;;
coreSeen := 0;;
dropSeen := 0;;
for n in [4,8,16,32,64] do
  for i in [1..NrSmallGroups(n)] do
    h := SmallGroup(n,i);
    for e in NormalSubgroups(h) do
      if Index(h,e) <> 4 or not IsAbelian(e) then continue; fi;
      if not IsCyclic(h/e) then continue; fi;
      coreSeen := coreSeen + 1;
      der := DerivedSubgroup(h);
      centExp2 := IsSubset(Centre(h), der) and ForAll(Elements(der), x -> x^2 = One(h));
      if Centralizer(h,e) = e and centExp2 then
        coreFail := coreFail + 1;
        Print("CORE COUNTEREXAMPLE ",n," ",i,"\n");
      fi;
      if Centralizer(h,e) <> e and centExp2 then
        dropSeen := dropSeen + 1;
      fi;
    od;
  od;
od;
Print("core pairs=",coreSeen," counters=",coreFail," exp2-central-but-larger-centralizer=",dropSeen,"\n");

# Identity screen: if H' is central of exponent 2 then [e,h^2]=1.
idFail := 0;;
idSeen := 0;;
for n in [8,16,32] do
  for i in [1..NrSmallGroups(n)] do
    h := SmallGroup(n,i);
    for e in NormalSubgroups(h) do
      if not IsAbelian(e) or Index(h,e) <> 4 or not IsCyclic(h/e) then continue; fi;
      der := DerivedSubgroup(h);
      if not IsSubset(Centre(h), der) then continue; fi;
      if not ForAll(Elements(der), x -> Order(x) <= 2) then continue; fi;
      idSeen := idSeen + 1;
      f := NaturalHomomorphismByNormalSubgroup(h,e);
      gens := Filtered(Elements(h), x -> Order(Image(f,x)) = 4);
      if gens = [] then
        idFail := idFail + 1;
        Print("ID NO GEN ",n," ",i,"\n");
        continue;
      fi;
      hh := gens[1];
      if not ForAll(Elements(e), x -> Comm(x, hh^2) = One(h)) then
        idFail := idFail + 1;
        Print("ID FAIL ",n," ",i,"\n");
      fi;
    od;
  od;
od;
Print("id pairs=",idSeen," fails=",idFail,"\n");
QUIT;
