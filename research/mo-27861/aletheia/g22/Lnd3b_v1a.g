Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/Lnd3b_v1lib.g");;
ORDERS := [8,12,16,18,24,27];; MAXK := 64;;
tot := 0;; strict := 0;; skips := 0;; viol := 0;; eqV := 0;; second := 0;;
for n in ORDERS do
  for i in [1..NrSmallGroups(n)] do
    P := SmallGroup(n,i); if i mod 25 = 0 then Print("progress ",n," ",i," tot=",tot," viol=",viol,"\n"); fi;
    for N in NormalSubgroups(P) do
      if IsTrivial(N) or Size(N)=Size(P) then continue; fi;
      pi := NaturalHomomorphismByNormalSubgroup(P,N);
      pi := pi*IsomorphismPcGroup(Image(pi));
      for p in Set(Factors(Size(N))) do
        r := VCheck(P,pi,p,MAXK);
        if r[4]="skip" then skips := skips+1; continue; fi;
        tot := tot+1;
        if not r[6] then viol := viol+1; fi;
        if r[2]>1 and r[1]>=2 then
          strict := strict+1;
          if r[4] <= r[3] then Print("STRICT FAIL ",[n,i,Size(N),p,r{[1..5]}],"\n"); viol:=viol+1; fi;
        fi;
        if r[1]>=2 and r[2]>1 and r[3]*r[2]^(r[1]-1) = r[4] then eqV := eqV+1; fi;
        # second iteration on small successors
        if true and Size(Source(r[7])) <= 128 then
          if IsSolvableGroup(Source(r[7])) then iso := IsomorphismPcGroup(Source(r[7])); else iso := IsomorphismPermGroup(Source(r[7])); fi; T := Image(iso);
          rho := InverseGeneralMapping(iso)*r[7];
          r2 := VCheck(T,rho,p,MAXK);
          if r2[4]<>"skip" then second := second+1;
            if not r2[6] then viol := viol+1; fi;
            if r2[2]>1 and r2[1]>=2 and r2[4]<=r2[3] then Print("STRICT FAIL2\n"); viol:=viol+1; fi;
          fi;
        fi;
      od;
    od;
  od;
  Print("order ",n," done tot=",tot," strict=",strict," eqBound=",eqV," skips=",skips," second=",second," viol=",viol,"\n");
od;
if viol=0 then Print("VERIFIER V1 PASS\n"); else Print("VERIFIER V1 FAIL ",viol,"\n"); fi;
QUIT_GAP(0);




