SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
T := X -> Subgroup(X, Filtered(AsList(X), x -> Order(x) <= 2));;
Amax := X -> Filtered(MaximalSubgroups(X), J -> IsSubset(J, T(X)));;
st := rec(pairs := 0, faith := 0, l4viol := [], l4ok := 0, l4zero := 0, h6guardN := 0, h6guardAll := 0, h6amaxfail := [], h6Hcases := 0, h6Hfail := []);;
Iso := function(U, V) return IdGroup(U) = IdGroup(V); end;;
Run := function(n, ids)
  local id, P, Phi, NS, Ns, Ms, N, M, D, K, Gs, Y, sM, sN, cyc, ell, L, H, t;
  for id in ids do
    P := SmallGroup(n, id); if IsAbelian(P) then continue; fi;
    Phi := FrattiniSubgroup(P); NS := NormalSubgroups(P);
    Ns := Filtered(NS, U -> Index(P,U)=4 and IsSubset(U,Phi));
    Ms := Filtered(NS, U -> Index(P,U)=4 and IsCyclic(P/U));
    for N in Ns do
      Gs := Filtered(MaximalSubgroups(P), U -> IsSubset(U, N));
      for M in Ms do
        if Size(ClosureGroup(M,N)) <> Size(P) then continue; fi;
        st.pairs := st.pairs + 1;
        D := Intersection(M, N); K := ClosureGroup(M, Phi);
        Y := ClosureGroup(D, FrattiniSubgroup(N));
        if ForAll(Gs, G -> not IsSubset(FrattiniSubgroup(N), CommutatorSubgroup(Y, G))) and IsSubset(D, Centre(M)) then
          st.faith := st.faith + 1;
          sM := Filtered(Flat(List(ConjugacyClassesSubgroups(M), AsList)), U -> Size(U) = Size(D) and U <> D and Iso(U, D));
          sN := Filtered(Flat(List(ConjugacyClassesSubgroups(N), AsList)), U -> Size(U) = Size(D) and U <> D and Iso(U, D));
          cyc := Length(sN); ell := Length(sM);
          if cyc = 0 and ell = 0 then st.l4zero := st.l4zero + 1;
          elif ell = 0 or (cyc > 0 and PValuation(cyc, 2) >= PValuation(ell, 2)) then
            if Length(st.l4viol) < 8 then Add(st.l4viol, [n, id, "cyclic side", cyc, "elementary side", ell, "D", IdGroup(D), "M~N", Iso(M,N)]); fi;
          else st.l4ok := st.l4ok + 1; fi;
        fi;
        # H6 local implications (no M~N assumption)
        if Length(Amax(N)) = 1 then
          st.h6guardN := st.h6guardN + 1;
          if ForAll(Gs, G -> ForAny(Difference(AsList(G), AsList(N)), x -> Order(x) = 2)) then
            st.h6guardAll := st.h6guardAll + 1;
            L := Intersection(N, K);
            if not (Amax(N) = [L] and ForAll(Gs, G -> Amax(G) = [Intersection(G, K)])) then
              if Length(st.h6amaxfail) < 5 then Add(st.h6amaxfail, [n, id]); fi; fi;
            H := Amax(M);
            t := First(AsList(N), x -> not x^2 in D);
            if Length(H) = 1 and not t^4 in H[1] then
              st.h6Hcases := st.h6Hcases + 1;
              if not (IsNormal(K, H[1]) and Index(K, H[1]) = 4 and IsCyclic(K/H[1])) then Add(st.h6Hfail, [n, id]); fi;
            fi;
          fi;
        fi;
      od;
    od;
  od;
  Print("after ", n, ": ", st, "\n");
end;;
Run(32, [1..51]);;
Run(64, [1..267]);;
Run(128, [1..400]);;
QUIT;
