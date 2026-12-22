# D1_check_member.g -- per-member filter for twisted 2-components (D1 part (e)(iv)).
# For every 2-group N of order n in LIST (census ../../search/out/ag_n_*.txt gives |Aut N|),
# keep N if: N noncyclic, |Aut N| a power of 2, Z(N) noncyclic of exponent >= 4.
# For those, compute W2 = { a in Z(Aut N) : a fixes Omega_1(Z(N)) pointwise } and test
# exp W2 >= exp Z(N)  (necessary for every member of a nonconstant twisted 2-orbit, any twist A).
# Parameters (set before Read or via -c): D1n (order), D1lo, D1hi (index range).
SizeScreen([200,40]);;
Census := function(n)
  local l, lo, f, k, x;
  l := [];
  for lo in [1,401..1+400*QuoInt(NrSmallGroups(n)-1,400)] do
    f := InputTextFile(Concatenation("../../search/out/ag_",String(n),"_",String(lo),".txt"));
    for k in [lo..Minimum(lo+399,NrSmallGroups(n))] do
      x := SplitString(ReadLine(f)," \n");
      if Int(x[1])<>n or Int(x[2])<>k or not x[3] in ["cyc","ok","big"] then Error("census"); fi;
      if x[3]="cyc" then Add(l,0); else Add(l,Int(x[4])); fi;
    od;
    CloseStream(f);
  od;
  return l;
end;;
IsTwoPower := x -> x >= 1 and x = 2^LogInt(x,2);;
RunMember := function(n, lo, hi)
  local l, i, N, Z, A, ZA, Om, W2, e, cand, surv, t0, mism;
  l := Census(n); cand := 0; surv := []; mism := 0; t0 := Runtime();
  for i in [lo..Minimum(hi,NrSmallGroups(n))] do
    if i mod 2000 = 0 then Print("progress ", i, " cand ", cand, " t ", QuoInt(Runtime()-t0,1000), "\n"); fi;
    if l[i] = 0 or not IsTwoPower(l[i]) then continue; fi;
    N := SmallGroup(n,i); Z := Centre(N);
    if IsCyclic(Z) or Exponent(Z) < 4 then continue; fi;
    cand := cand + 1;
    A := AutomorphismGroup(N);
    if Size(A) <> l[i] then mism := mism + 1; Print("MISMATCH ",[n,i],"\n"); fi;
    ZA := Centre(A);
    Om := Omega(Z,2,1);
    W2 := Filtered(AsList(ZA), a -> ForAll(GeneratorsOfGroup(Om), z -> Image(a,z) = z));
    e := Maximum(List(W2, Order));
    if e >= Exponent(Z) then Add(surv,[n,i,AbelianInvariants(Z),Size(A),e]); Print("SURVIVOR ",[n,i,AbelianInvariants(Z),e],"\n"); fi;
  od;
  Print("order ",n," range ",[lo,hi]," candidates ",cand," census mismatches ",mism,
        " survivors ",Length(surv)," time(s) ",QuoInt(Runtime()-t0,1000),"\n");
  Print("survivor list ",surv,"\nDONE\n");
end;;
RunMember(D1n, D1lo, D1hi);
QUIT;
