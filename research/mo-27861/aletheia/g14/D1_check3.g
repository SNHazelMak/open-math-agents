# D1_check3.g -- census input for D1(e)(iii): every noncyclic 2-group N with |N| <= 256 has |Aut N| >= |N|.
# Reads the |Aut| census ../../search/out/ag_n_*.txt; recomputes all orders <= 64 directly, recomputes
# all equality cases and a random sample at orders 128, 256, and checks that 'cyc' rows are exactly the cyclic groups.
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
ok := true;; eq := [];;
Reset(GlobalMersenneTwister, 27861);;
for n in [4,8,16,32,64,128,256] do
  l := Census(n);
  cyc := Filtered([1..Length(l)], i -> l[i] = 0);
  if cyc <> [1] or not IsCyclic(SmallGroup(n,1)) then ok := false; Print("cyc rows unexpected ", n, cyc, "\n"); fi;
  bad := Filtered([1..Length(l)], i -> l[i] <> 0 and l[i] < n);
  if bad <> [] then ok := false; Print("|Aut|<|N| at ", n, " ", bad, "\n"); fi;
  e := Filtered([1..Length(l)], i -> l[i] = n);
  Append(eq, List(e, i -> [n,i]));
  if n <= 64 then tst := [2..Length(l)];
  else tst := Set(Concatenation(e, List([1..150], k -> Random([2..Length(l)])))); fi;
  for i in tst do
    if Size(AutomorphismGroup(SmallGroup(n,i))) <> l[i] then ok := false; Print("census mismatch ", [n,i], "\n"); fi;
  od;
  Print("order ", n, ": groups ", Length(l), ", min |Aut|/|N| over noncyclic = ",
        Minimum(List([2..Length(l)], i -> l[i]))/n, ", recomputed ", Length(tst), "\n");
od;
Print("equality cases |Aut N| = |N|: ", eq, "\n");
if ok then Print("CHECK3 PASS\n"); else Print("CHECK3 FAIL\n"); fi;
QUIT;
