SizeScreen([6000, 24]);
F := FreeGroup("a","b","u");
a := F.1;; b := F.2;; u := F.3;;
sig := GroupHomomorphismByImages(F, F, [a,b,u], [b, (a*b)^-1, u]);
orb := function(w) return [w, Image(sig, w), Image(sig, Image(sig, w))]; end;
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
V4 := ElementaryAbelianGroup(IsPcGroup, 4);; v4 := MinimalGeneratingSet(V4);;
tw := orb(u^-1*a*u*a^-1*b^-2);

Build := function(rels, cls)
  local Q, ep, P, pa, pb, pu, phi, nu;
  Q := F / rels;
  ep := EpimorphismPGroup(Q, 2, cls);
  P := Image(ep);
  pa := Image(ep, Q.1); pb := Image(ep, Q.2); pu := Image(ep, Q.3);
  phi := GroupHomomorphismByImages(P, C4, [pa,pb,pu], [c4^2, One(C4), c4]);
  nu := GroupHomomorphismByImages(P, V4, [pa,pb,pu], [v4[1], v4[2], One(V4)]);
  if phi = fail or nu = fail or Size(Image(phi)) <> 4 or Size(Image(nu)) <> 4 then
    return fail;
  fi;
  return rec(P:=P, a:=pa, b:=pb, u:=pu, M:=Kernel(phi), N:=Kernel(nu));
end;

Diag := function(tag, R)
  local M, N, D, words, w, g;
  if R = fail then Print(tag, " fail\n"); return; fi;
  M := R.M; N := R.N; D := Intersection(M, N);
  Print("==== ", tag, " |P|=", Size(R.P), " |D|=", Size(D), "\n");
  Print("Mab ", AbelianInvariants(M), " Nab ", AbelianInvariants(N), "\n");
  Print("|M'|=", Size(DerivedSubgroup(M)), " |N'|=", Size(DerivedSubgroup(N)),
        " |P'|=", Size(DerivedSubgroup(R.P)), "\n");
  Print("PhiM ", Size(FrattiniSubgroup(M)), " PhiN ", Size(FrattiniSubgroup(N)),
        " DcapPhiN ", Size(Intersection(D, FrattiniSubgroup(N))), "\n");
  words := [["a", R.a], ["b", R.b], ["u", R.u], ["a2", R.a^2], ["b2", R.b^2],
            ["u2", R.u^2], ["u4", R.u^4], ["ab", Comm(R.a,R.b)], ["au", Comm(R.a,R.u)]];
  for w in words do
    g := w[2];
    Print("  ", w[1], " ord ", Order(g),
          " inM ", g in M, " inN ", g in N,
          " inM' ", g in DerivedSubgroup(M),
          " inN' ", g in DerivedSubgroup(N), "\n");
  od;
end;

R1 := Concatenation(orb(a^16), [u^8], tw);
Diag("T1", Build(R1, 5));
R2 := Concatenation(orb(a^16), [u^16], tw);
Diag("T2", Build(R2, 5));

# bigger twist variants, allow up to 2^20
O2Big := function(tag, rels, cls)
  local R;
  R := Build(rels, cls);
  if R = fail then
    Print(tag, " fail or bad\n"); return;
  fi;
  if Size(R.P) > 2^20 then
    Print(tag, " |P|=", Size(R.P), " too big\n"); return;
  fi;
  Diag(tag, R);
end;
O2Big("T8c4", Concatenation(orb(a^16), [u^8], orb(u^-1*a*u*a^-5)), 4);
O2Big("T10c4", Concatenation(orb(a^16), [u^8], orb(u^-1*a*u*a*b^-2)), 4);
O2Big("weak", Concatenation(orb(a^32), [u^32], tw), 5);
QUIT;
