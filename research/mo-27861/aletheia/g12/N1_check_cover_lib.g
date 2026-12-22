# N1 check 2: T-orbits of all covers P -> Q with Q in {D8, Q8} and |N| = |P|/8 in {8,16} (|P| = 64, 128).
# Argument: order n.  Uses the necessary conditions (f1),(f2) and "R is a 2-group" (O5 sec. 3,4).
SizeScreen([220,100]);;
Read("N1_check_lib.g");
Print("GAP ",GAPInfo.Version,"\n");
RunCovers:=function(n,cap,depth)
  local i,P,Z,Ns,N,o,stats,fates,t0,surv,ncov,pre;
  stats:=rec(); surv:=[]; ncov:=0; pre:=0; t0:=Runtime();
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i);
    if IsAbelian(P) then continue; fi;
    Z:=Centre(P);
    # Z(P) maps onto Z(Q)=C2 with kernel C, rank Omega_1(C) >= 2: so |Z| >= 8 and rank Omega_1(Z) >= 2
    if Size(Z)<8 or N1Omega1Rank(Z)<2 then continue; fi;
    pre:=pre+1;
    Ns:=Filtered(NormalSubgroups(P),N->Size(N)=n/8 and IdGroup(P/N) in [[8,3],[8,4]]);
    for N in Ns do
      ncov:=ncov+1;
      o:=N1Orbit(P,N,cap,depth);
      if not IsBound(stats.(o.fate)) then stats.(o.fate):=0; fi;
      stats.(o.fate):=stats.(o.fate)+1;
      if o.fate in ["repeat","big","depth"] then
        Add(surv,[n,i,IdGroup(P/N),o]);
        Print("SURVIVOR ",[n,i,IdGroup(P/N)]," ",o,"\n");
      fi;
    od;
  od;
  Print("order ",n,": groups passing centre prefilter ",pre,", covers ",ncov,", fates ",stats,
        ", time ",Int((Runtime()-t0)/1000),"s\n");
  return surv;
end;;
