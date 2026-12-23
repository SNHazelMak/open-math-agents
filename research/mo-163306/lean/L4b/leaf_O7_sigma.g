# L4b leaf_O7: screen Lemmas S1-S3 and T of leaf_O7_draft.md (index-2 Chermak-Delgado members).
# For X with m(X) = |X||Z(X)| (X is the top of its own CD lattice), SigmaCD(X) = index-2 subgroups Y with
# |C_X(Y)| = 2|Z(X)|.  Rep a_Y in C_X(Y) \ Z(X); value c_Y = the nontrivial element of [a_Y, X].
# S1: [a_Y,X] = {1,c_Y}, c_Y a central involution, C_X(a_Y) = Y, a_Y^2 in Z(X).
# S2: Y1 <> Y2 in Sigma, Y3 third subgroup over Y1 meet Y2: Y3 in Sigma iff c1 = c2, and then c3 = c1.
# S3: if a_Y1, a_Y2 do not commute then c1 = c2.
# T : for Y in Sigma with rep a: SigmaCD(X)\{Y} with rep in Y is exactly
#     { C_X(b) : b in Y \ Z(Y), |Y:C_Y(b)| = 2, C_Y(C_Y(b)) = Z(Y)<b>, C_X(b) not <= Y },
#     and every point with rep outside Y has value c_Y.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

CDm := function(X)
  return Maximum(List(ConjugacyClassesSubgroups(X), c -> Size(Representative(c)) *
           Size(Centralizer(X, Representative(c)))));
end;;

SigmaCD := function(X)
  local Z, res, Y, C, a, c;
  Z := Centre(X); res := [];
  for Y in MaximalSubgroups(X) do
    C := Centralizer(X, Y);
    if Size(C) = 2 * Size(Z) then
      a := First(AsList(C), x -> not x in Z);
      c := Set(List(GeneratorsOfGroup(X), g -> Comm(a, g)));
      c := Filtered(c, x -> x <> One(X));
      Add(res, rec(Y := Y, a := a, c := c));
    fi;
  od;
  return res;
end;;

Screen := function(n, cap)
  local st, id, X, Z, S, s, s1, s2, Y3, inS, i, j, clock, img, Y, a, ZY, pts, pred, b, CYb, ok;
  st := rec(groups := 0, top := 0, points := 0, pairs := 0, merges := 0, transfers := 0, fail := 0);
  clock := Runtime();
  for id in [1..NrSmallGroups(n)] do
    if Runtime() - clock > cap then Print("capped at id ", id, "\n"); break; fi;
    X := SmallGroup(n, id);
    if IsAbelian(X) then continue; fi;
    st.groups := st.groups + 1;
    Z := Centre(X);
    if CDm(X) <> Size(X) * Size(Z) then continue; fi;
    st.top := st.top + 1;
    S := SigmaCD(X);
    for s in S do
      st.points := st.points + 1;
      img := Set(List(AsList(X), g -> Comm(s.a, g)));
      if not (Length(s.c) = 1 and Size(img) = 2 and s.c[1] in Z and Order(s.c[1]) = 2
              and Centralizer(X, s.a) = s.Y and s.a^2 in Z) then
        st.fail := st.fail + 1; Print("S1 fail ", id, "\n");
      fi;
    od;
    for i in [1..Length(S)] do for j in [i+1..Length(S)] do
      s1 := S[i]; s2 := S[j]; st.pairs := st.pairs + 1;
      Y3 := First(MaximalSubgroups(X), M -> M <> s1.Y and M <> s2.Y and
                  IsSubgroup(M, Intersection(s1.Y, s2.Y)));
      inS := First(S, s -> s.Y = Y3);
      if (inS <> fail) <> (s1.c = s2.c) then st.fail := st.fail + 1; Print("S2 fail ", id, "\n"); fi;
      if inS <> fail then
        st.merges := st.merges + 1;
        if inS.c <> s1.c then st.fail := st.fail + 1; Print("S2c fail ", id, "\n"); fi;
      fi;
      if Comm(s1.a, s2.a) <> One(X) and s1.c <> s2.c then
        st.fail := st.fail + 1; Print("S3 fail ", id, "\n");
      fi;
    od; od;
    for s in S do
      Y := s.Y; a := s.a; ZY := Centre(Y);
      if ZY <> Centralizer(X, Y) then st.fail := st.fail + 1; Print("T0 fail ", id, "\n"); fi;
      pts := Set(List(Filtered(S, t -> t.Y <> Y and t.a in Y), t -> t.Y));
      pred := [];
      for b in AsList(Y) do
        if b in ZY then continue; fi;
        CYb := Centralizer(Y, b);
        if Index(Y, CYb) = 2 and Size(Centralizer(Y, CYb)) = 2 * Size(ZY)
           and not IsSubgroup(Y, Centralizer(X, b)) then
          AddSet(pred, Centralizer(X, b));
        fi;
      od;
      st.transfers := st.transfers + 1;
      if pts <> pred then st.fail := st.fail + 1; Print("T fail ", id, "\n"); fi;
      for ok in Filtered(S, t -> not t.a in Y) do
        if ok.c <> s.c then st.fail := st.fail + 1; Print("T2 fail ", id, "\n"); fi;
      od;
    od;
  od;
  Print("order ", n, ": ", st, "\n");
end;;

Screen(16, 60000);
Screen(32, 120000);
Screen(64, 300000);
QUIT;

