SizeScreen([4000,24]);
LoadPackage("smallgrp");
# Screens for leaf_O4_strictMixed (L4b), fullFour row.
# PF : product formula  G = A T, A,T normal, T abelian  =>  Phi(G) = Phi(A) T^2 [A,T].
# FF : G = N<b>, [N:G]=2, U elementary abelian normal, [b,N] <= U, b^2 in U,
#      [Phi(N),U] = 1  =>  Phi(Phi(G)) = Phi(Phi(N)).
# QF : G = N<b>, b in abelian normal B, T0 normal with [B,N]B^2 <= T0 <= B,
#      Zc := [T0,N] T0^2, |Zc| <= 2, Zc central, Zc <= Q(N)  =>  Q(G) = Q(N),
#      where Q(Y) = [Phi(Y),Y] Phi(Phi(Y)).
Sq := Y -> Subgroup(Y, List(AsList(Y), x -> x^2));
Q := function(Y) local F; F := FrattiniSubgroup(Y);
  return ClosureGroup(CommutatorSubgroup(F, Y), FrattiniSubgroup(F)); end;
pf := [0,0]; ff := [0,0,0]; qf := [0,0,0];
for n in [32, 64] do
  for i in [1..NumberSmallGroups(n)] do
    if n = 64 and i mod 3 <> 0 then continue; fi;
    G := SmallGroup(n, i);
    if IsAbelian(G) then continue; fi;
    nor := NormalSubgroups(G);
    ab := Filtered(nor, x -> IsAbelian(x) and Size(x) > 1);
    # PF
    if n = 64 and i mod 9 <> 0 then nor2 := []; else nor2 := nor; fi;
    for A in nor2 do
      for T in ab do
        if Size(A) < Size(G) and Size(ClosureGroup(A, T)) = Size(G) then
          pf[1] := pf[1] + 1;
          if FrattiniSubgroup(G) <> ClosureGroup(ClosureGroup(FrattiniSubgroup(A), Sq(T)),
                CommutatorSubgroup(A, T)) then
            pf[2] := pf[2] + 1; Print("FAIL PF ", [n,i], "\n");
          fi;
        fi;
      od;
    od;
    mx := Filtered(MaximalSubgroupClassReps(G), x -> IsNormal(G, x));
    for N in mx do
      b := First(GeneratorsOfGroup(G), x -> not x in N);
      # FF with U = normal closure of b^2 and [b,N]
      U := NormalClosure(G, ClosureGroup(Subgroup(G, [b^2]),
             CommutatorSubgroup(Subgroup(G, [b]), N)));
      ff[1] := ff[1] + 1;
      if IsElementaryAbelian(U) and
         IsSubgroup(Centralizer(G, U), FrattiniSubgroup(N)) then
        ff[2] := ff[2] + 1;
        if FrattiniSubgroup(FrattiniSubgroup(G)) <> FrattiniSubgroup(FrattiniSubgroup(N)) then
          ff[3] := ff[3] + 1; Print("FAIL FF ", [n,i], "\n");
        fi;
      fi;
      # QF
      QN := Q(N);
      for B in ab do
        if IsSubgroup(N, B) then continue; fi;
        T0 := NormalClosure(G, ClosureGroup(CommutatorSubgroup(B, N), Sq(B)));
        if not IsSubgroup(B, T0) then continue; fi;
        Zc := ClosureGroup(CommutatorSubgroup(T0, N), Sq(T0));
        qf[1] := qf[1] + 1;
        if Size(Zc) <= 2 and IsSubgroup(Centre(G), Zc) and IsSubgroup(QN, Zc) then
          bb := First(AsList(B), x -> not x in N);
          GG := ClosureGroup(N, bb);
          qf[2] := qf[2] + 1;
          if Q(GG) <> QN then qf[3] := qf[3] + 1; Print("FAIL QF ", [n,i], "\n"); fi;
        fi;
      od;
    od;
  od;
  Print(n, " PF tests/fails=", pf, " FF tests/hits/fails=", ff, " QF tests/hits/fails=", qf, "\n");
od;
QUIT;


