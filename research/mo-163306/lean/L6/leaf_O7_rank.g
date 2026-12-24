## L6 leaf_O7: linear-algebra screen for the I.low rank-profile classification.
## Model: Rbar = R/Y = GF(2)^n, zb = z mod Y (may be 0), Zb: V -> Rbar injective
## with Zb(v) notin <zb> (T1 meet Z = 1), b: V -> Rbar linear (b_v = psi(k_v) mod Y).
## Ranks in G_v of the seven nonzero vectors of E(G_v)/R = <u,w,y>:
## u:1, w:1, uw:2, y:2+dim<b_v>, uy:2+dim<zb,b_v>, wy:2+dim<Zb_v+b_v>,
## uwy:2+dim<zb,Zb_v+b_v>.
## Claim: the multiset is v-independent iff (b = 0 or b = Zb) or
## (for all v: b_v notin <zb> and b_v notin Zb_v+<zb>).
SizeScreen([4000,24]);
F := GF(2);
dimsp := function(l) local m; m := Filtered(l, x -> not IsZero(x));
  if m = [] then return 0; fi; return RankMat(m); end;
fails := 0; tests := 0; inv := 0; classA := 0; classC := 0;
for n in [2..4] do
  sp := Elements(F^n);
  for zb in sp do
    for z1 in sp do for z2 in sp do
      if dimsp([z1,z2]) <> 2 then continue; fi;
      Zb := [z1, z2, z1+z2];
      if ForAny(Zb, x -> dimsp([x, zb]) = dimsp([zb])) then continue; fi;
      for b1 in sp do for b2 in sp do
        b := [b1, b2, b1+b2];
        prof := List([1..3], i -> SortedList([1,1,2,
           2+dimsp([b[i]]), 2+dimsp([zb,b[i]]),
           2+dimsp([Zb[i]+b[i]]), 2+dimsp([zb, Zb[i]+b[i]])]));
        tests := tests + 1;
        isinv := prof[1] = prof[2] and prof[2] = prof[3];
        A := ForAll(b, IsZero) or b = Zb;
        C := ForAll([1..3], i -> dimsp([zb, b[i]]) > dimsp([zb])
               and dimsp([zb, Zb[i]+b[i]]) > dimsp([zb]));
        if isinv then inv := inv + 1; fi;
        if A then classA := classA + 1; fi;
        if C then classC := classC + 1; fi;
        if isinv <> (A or C) then fails := fails + 1;
          Print("FAIL n=",n," zb=",zb," Zb=",Zb," b=",b," prof=",prof,"\n"); fi;
      od; od;
    od; od;
  od;
od;
Print("tests=",tests," invariant=",inv," classA=",classA," classC=",classC," fails=",fails,"\n");
QUIT;
