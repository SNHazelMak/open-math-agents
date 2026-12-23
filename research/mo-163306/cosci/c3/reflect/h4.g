SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
st := rec(pairs := 0, faith := 0, faithMN := 0, l4viol := [], l4ok := 0, l4zero := 0);;
Iso := function(U, V) if Size(U) <= 256 then return IdGroup(U) = IdGroup(V); fi; return IsomorphismGroups(U, V) <> fail; end;;
Run := function(n, ids)
  local id, P, Phi, NS, Ns, Ms, N, M, D, Gs, Y, sM, sN, cyc, ell, FN, mn;
  for id in ids do
    P := SmallGroup(n, id); if IsAbelian(P) then continue; fi;
    if RankPGroup(P) < 3 then continue; fi;
    Phi := FrattiniSubgroup(P); NS := NormalSubgroups(P);
    Ns := Filtered(NS, U -> Index(P,U)=4 and IsSubset(U,Phi));
    Ms := Filtered(NS, U -> Index(P,U)=4 and IsCyclic(P/U));
    for N in Ns do
      Gs := Filtered(MaximalSubgroups(P), U -> IsSubset(U, N)); FN := FrattiniSubgroup(N);
      for M in Ms do
        if Size(ClosureGroup(M,N)) <> Size(P) then continue; fi;
        st.pairs := st.pairs + 1;
        D := Intersection(M, N);
        if not IsSubset(D, Centre(M)) then continue; fi;
        Y := ClosureGroup(D, FN);
        if ForAll(Gs, G -> not IsSubset(FN, CommutatorSubgroup(Y, G))) then
          st.faith := st.faith + 1;
          mn := Iso(M, N); if mn then st.faithMN := st.faithMN + 1; fi;
          if st.faith > 60 and not mn then continue; fi;
          sM := Filtered(Flat(List(ConjugacyClassesSubgroups(M), AsList)), U -> Size(U) = Size(D) and U <> D and Iso(U, D));
          sN := Filtered(Flat(List(ConjugacyClassesSubgroups(N), AsList)), U -> Size(U) = Size(D) and U <> D and Iso(U, D));
          cyc := Length(sN); ell := Length(sM);
          if cyc = 0 and ell = 0 then st.l4zero := st.l4zero + 1;
          elif ell = 0 or (cyc > 0 and PValuation(cyc, 2) >= PValuation(ell, 2)) then
            if Length(st.l4viol) < 10 then Add(st.l4viol, [n, id, "cyc", cyc, "ell", ell, "D", IdGroup(D), "M~N", mn]); fi;
          else st.l4ok := st.l4ok + 1; fi;
        fi;
      od;
    od;
  od;
  Print("after ", n, " ", ids[1], "..", ids[Length(ids)], ": ", st, "\n");
end;;
Run(128, [401..2328]);;
Run(256, [1..3000]);;
QUIT;
