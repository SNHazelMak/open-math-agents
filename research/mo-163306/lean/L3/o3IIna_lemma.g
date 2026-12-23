# Tests for L3/leaf_O3_II_na_draft.md.
# For every Case-2 configuration (P, M, N) with M ~ N and every A = f^{-1}(D)
# in the Aut(M)-orbit of one transported D:
#  (X)  [D,M]D^2 <= A                                   (always, Lemma 1)
#  Case II (DA = H_v0):
#  (I1) every involution of M lies in DA               (Lemma 2)
#  (L)  if D cap A is normal in P, then some G_v \ N has no involution (Lemma 3)
# Data: how often D cap A is normal / not normal, and exterior involution patterns.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

O3Test := function(n, from, to)
  local id,P,NS,Phi,Ns,Ms,M,N,D,f,Ds,orb,B,J,D0,Gs,invs,ext,stats,i,A,X,cnt,nrm;
  stats := rec(cfg:=0, caseI:=0, caseII:=0, Xfail:=0, I1fail:=0,
               nrmII:=0, nrmII_allext:=0, nnII:=0, nnII_allext:=0, nrmI:=0);
  for i in [from..Minimum(to,NrSmallGroups(n))] do
    P := SmallGroup(n,i);
    if IsAbelian(P) then continue; fi;
    NS := NormalSubgroups(P); Phi := FrattiniSubgroup(P);
    Ns := Filtered(NS, x -> Index(P,x)=4 and IsSubset(x,Phi));
    Ms := Filtered(NS, x -> Index(P,x)=4 and not IsSubset(x,Phi));
    if Ns=[] or Ms=[] then continue; fi;
    invs := Filtered(AsList(P), x -> Order(x)=2);
    for N in Ns do for M in Ms do
      D := Intersection(M,N);
      if Index(P,D) <> 16 then continue; fi;
      if IdGroup(M) <> IdGroup(N) then continue; fi;
      f := IsomorphismGroups(M,N);
      if f = fail then continue; fi;
      stats.cfg := stats.cfg+1;
      Gs := Filtered(NS, x -> Index(P,x)=2 and IsSubset(x,N));
      ext := List(Gs, G -> ForAny(invs, x -> x in G and not x in N));
      X := ClosureGroup(CommutatorSubgroup(D,M), Agemo(D,2));
      Ds := PreImagesSet(f, D);
      A := AutomorphismGroup(M);
      orb := Orbit(A, Ds, function(S,a) return Image(a,S); end);
      for B in orb do
        if not IsSubset(B,X) then stats.Xfail := stats.Xfail+1; fi;
        J := ClosureGroup(D,B);
        D0 := Intersection(D,B);
        if Size(J) = 4*Size(D) then
          stats.caseI := stats.caseI+1;
          if IsNormal(P,D0) then stats.nrmI := stats.nrmI+1; fi;
          continue;
        fi;
        stats.caseII := stats.caseII+1;
        if not ForAll(invs, x -> not x in M or x in J) then
          stats.I1fail := stats.I1fail+1; fi;
        if IsNormal(P,D0) then
          stats.nrmII := stats.nrmII+1;
          if ForAll(ext, e->e) then
            stats.nrmII_allext := stats.nrmII_allext+1;
            Print("LEMMA FAIL ", [n,i], "\n");
          fi;
        else
          stats.nnII := stats.nnII+1;
          if ForAll(ext, e->e) then stats.nnII_allext := stats.nnII_allext+1; fi;
        fi;
      od;
    od; od;
  od;
  return stats;
end;;
