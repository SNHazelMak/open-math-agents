# C4_screen.g (revised claim C4_rev.md).
# For m=4..8: P_m from the relators (C4.1); Claim 1 invariants; the four
# explicit automorphisms lambda, s=h_{-1,0}, u=h_{5,0}, v=h_{q-1,1} of the
# proof and the defining relations of D8 x C_q x C_2 among them; they
# generate the ACTUAL automorphism group U = AutomorphismGroup(P_m) (note:
# AUTPGRP's R.group is the INPUT group, so it is never used as Aut);
# H = pc image of U has class 2 (so H is not ~ P_m, which has class 3),
# rank 4, |H'| = 2, centre C2 x C2 x C_q; |Aut(H)| = 1024 q = 64 |P_m|.
LoadPackage("autpgrp");;

bad := "";
Fail := function(msg)
  if bad = "" then bad := msg; fi;
  Print("  fail: ",msg,"\n");
end;

Screen := function(m)
  local n,q,F,G,iso,a,b,t,c,z,ms,lam,h,s,u,v,gens,U,H,R2;
  n := 2^m; q := n/4; ms := Concatenation(" m=",String(m));
  F := FreeGroup("a","b","t");
  G := F / [F.1^n, F.2^2, F.3^2, Comm(F.1,F.2),
            F.1^F.3/(F.1^(q+1)*F.2), F.2^F.3/(F.1^(2*q)*F.2)];
  iso := IsomorphismPcGroup(G);
  a := Image(iso,G.1); b := Image(iso,G.2); t := Image(iso,G.3);
  G := Image(iso);
  c := a^q*b; z := a^(2*q);
  # Claim 1
  if Size(G) <> 2^(m+2) then Fail(Concatenation("order",ms)); fi;
  if RankPGroup(G) <> 2 then Fail(Concatenation("rank",ms)); fi;
  if NilpotencyClassOfGroup(G) <> 3 then Fail(Concatenation("class",ms)); fi;
  if AbelianInvariants(Centre(G)) <> [2^(m-1)]
     or Centre(G) <> Group(a^2*b) then Fail(Concatenation("centre",ms)); fi;
  if DerivedSubgroup(G) <> Group(c) or Order(c) <> 4 or c^2 <> z
     or Centralizer(G,DerivedSubgroup(G)) <> Group(a,b)
     then Fail(Concatenation("derived",ms)); fi;
  # the explicit automorphisms of the proof
  lam := GroupHomomorphismByImages(G,G,[a,b,t],[a,b,c*t]);
  h := function(i,e)
    return GroupHomomorphismByImages(G,G,[a,b,t],[a^i*b^e,z^e*b,t]);
  end;
  s := h(-1,0); u := h(5,0); v := h(q-1,1);
  gens := [lam,s,u,v];
  if fail in gens or not ForAll(gens,IsBijective) then
    Fail(Concatenation("explicit automorphisms",ms)); return;
  fi;
  if List(gens,Order) <> [4,2,q,2] or s*lam*s^-1 <> lam^-1
     or ForAny([u,v],x->x*lam<>lam*x) or ForAny([u,v],x->x*s<>s*x)
     or u*v <> v*u then
    Fail(Concatenation("explicit relations",ms));
  fi;
  # Claim 2: the actual automorphism group
  U := AutomorphismGroup(G);
  if Size(U) <> Size(G) or Size(U) <> 8*q*2 then
    Fail(Concatenation("|Aut P|",ms));
  fi;
  if not ForAll(gens,x->x in U) or Size(Group(gens)) <> Size(U) then
    Fail(Concatenation("explicit generators",ms));
  fi;
  # Claim 3: structure of H = Aut(P_m)
  H := Image(IsomorphismPcGroup(U));
  if Size(H) <> Size(U) or not IsPGroup(H) or PrimePGroup(H) <> 2 then
    Fail(Concatenation("Aut 2-group",ms));
  fi;
  if NilpotencyClassOfGroup(H) <> 2 or RankPGroup(H) <> 4
     or Size(DerivedSubgroup(H)) <> 2
     or AbelianInvariants(Centre(H)) <> [2,2,q] then
    Fail(Concatenation("Aut invariants",ms));
  fi;
  # Claim 4: the second automorphism group (of the actual Aut)
  R2 := AutomorphismGroupPGroup(H);
  if not IsIdenticalObj(R2.group,H) then Fail(Concatenation("R2.group",ms)); fi;
  if R2.size <> 1024*q or R2.size <> 64*Size(G)
     or Set(Factors(R2.size)) <> [2] then
    Fail(Concatenation("|Aut^2 P|",ms));
  fi;
  Print("m=",m," |P|=",Size(G)," cl(P)=",NilpotencyClassOfGroup(G),
        " |AutP|=",Size(U)," cl(AutP)=",NilpotencyClassOfGroup(H),
        " Z(AutP)=",AbelianInvariants(Centre(H)),
        " |Aut2P|=",R2.size," time=",Runtime(),"\n");
end;

for m in [4..8] do Screen(m); od;

if bad = "" then
  Print("SCREEN PASS\n");
else
  Print("SCREEN FAIL ",bad,"\n");
fi;
QUIT;
