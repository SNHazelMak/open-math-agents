SizeScreen([4000,24]);
LoadPackage("smallgrp");
cnt := rec(t1:=0,f1:=0,t2:=0,f2:=0,t4:=0,f4:=0);
CDmem := function(P)
  local subs, w, m;
  subs := Concatenation(List(ConjugacyClassesSubgroups(P), AsList));
  w := List(subs, A -> Size(A)*Size(Centralizer(P, A)));
  m := Maximum(w);
  return subs{Filtered([1..Length(subs)], i -> w[i] = m)};
end;
for n in [16,32,64] do
 for id in [1..NrSmallGroups(n)] do
  if n=64 and id mod 5 <> 0 then continue; fi;
  P := SmallGroup(n,id);
  if IsAbelian(P) then continue; fi;
  # T1: lattice closure and index duality
  if n <= 32 then
   mem := CDmem(P);
   for A1 in mem do for A2 in mem do
     cnt.t1 := cnt.t1+1;
     Jn := ClosureGroup(A1,A2);
     if not Jn in mem then cnt.f1:=cnt.f1+1; Print("T1 join fail ",[n,id],"\n"); fi;
     if Centralizer(P,Jn) <> Intersection(Centralizer(P,A1),Centralizer(P,A2)) then cnt.f1:=cnt.f1+1; fi;
     if IsSubset(A2,A1) and Index(A2,A1) <> Index(Centralizer(P,A1),Centralizer(P,A2)) then cnt.f1:=cnt.f1+1; Print("T1 idx fail\n"); fi;
   od; od;
  fi;
  Pd := DerivedSubgroup(P); ZP := Centre(P);
  for A in Filtered(NormalSubgroups(P), IsAbelian) do
    A1 := CommutatorSubgroup(A,P); A2 := CommutatorSubgroup(A1,P);
    if IsTrivial(CommutatorSubgroup(A2,P)) then
      cnt.t2 := cnt.t2+1;
      if not (IsSubset(A2, CommutatorSubgroup(A,Pd)) and IsTrivial(CommutatorSubgroup(A1,Pd))) then
        cnt.f2 := cnt.f2+1; Print("T2 fail ",[n,id],"\n"); fi;
    fi;
    # T4: for y with [A,y] in elementary ImgY <= A, [ImgY,y] central, [A^2,y]=1 => [a,y^2]=[a,y,y]
    for y in Filtered(AsList(P), x -> Order(x) <= 8){[1..Minimum(12, Size(P))]} do
      ImgY := Group(Concatenation([One(P)], List(AsList(A), a -> Comm(a,y))));
      if not (IsSubset(A,ImgY) and IsElementaryAbelian(ImgY)) then continue; fi;
      if not IsSubset(ZP, CommutatorSubgroup(ImgY, Group(y))) then continue; fi;
      if not ForAll(AsList(A), a -> Comm(a^2,y) = One(P)) then continue; fi;
      for a in AsList(A) do
        cnt.t4 := cnt.t4+1;
        if Comm(a,y^2) <> Comm(Comm(a,y),y) then cnt.f4 := cnt.f4+1; Print("T4 fail ",[n,id],"\n"); fi;
      od;
    od;
  od;
 od;
od;
Print("RESULT ", cnt, "\n");
QUIT;
