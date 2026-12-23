Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g20/L2p_ver1_lib.g");;
famids:=[];
for Ez in [2,4,8,16,32,64,128] do for m in [2,4,8,16,32,64,128] do
  if m<=Ez and m^2*Ez<=256 then
    Add(famids,[IdGroup(ModelM(Ez,m)),Ez,m]);
  fi; od; od;
Print("family ids ",famids,"\n");
bad:=0; ncand:=0; nall:=0;
for n in [3..8] do
  for i in [1..NrSmallGroups(2^n)] do
    P:=SmallGroup(2^n,i);
    ZP:=Centre(P);
    if IsCyclic(ZP) and not IsAbelian(P) and IsSubset(ZP,DerivedSubgroup(P)) then
      nall:=nall+1;
      A:=AutSucc(P);
      if IsPGroup(A) and PrimePGroup(A)=2 then
        ncand:=ncand+1;
        Ez:=Size(ZP); ez:=Exponent(Centre(A)); eab:=Maximum(Concatenation([1],AbelianInvariants(A)));
        fm:=First(famids,r->r[1]=[2^n,i]);
        Print([2^n,i]," Ez=",Ez," |A|=",Size(A)," expZA=",ez," expAb=",eab," fam=",fm,"\n");
        if Ez=2 then
          if [2^n,i]<>[8,3] or IdGroup(A)<>[8,3] then bad:=bad+1; Print("BAD Ez=2\n"); fi;
        else
          if ez>Ez or Minimum(ez,eab)>=Ez then bad:=bad+1; Print("BAD ineq\n"); fi;
          if (ez=Ez) <> (fm<>fail and fm[3]>=4) then bad:=bad+1; Print("BAD equality char\n"); fi;
          if fm<>fail then
            if Size(A)<>fm[3]^3*Ez/2 or eab<>Maximum(2,Ez/4) then bad:=bad+1; Print("BAD family formula\n"); fi;
          fi;
        fi;
      fi;
    fi;
  od;
  Print("done order ",2^n," class2cyc=",nall," cand=",ncand,"\n");
od;
# every family member with order<=256 must have appeared as a candidate (Aut 2-group)
Print("bad=",bad,"\n");
if bad=0 then Print("VER A PASS\n"); else Print("VER A FAIL\n"); fi;
QUIT;
