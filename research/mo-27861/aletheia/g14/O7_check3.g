# Reuse the g13/O4r2 list of prime-power orders, checking the 2-primary equality cases directly.
SizeScreen([256,100]);;
O7census := function(n)
  local lo,f,i,v,s,g,A,B,k,id,cyc,equal,tag;
  cyc := 0; equal := 0;
  for lo in [1,401..1+400*QuoInt(NrSmallGroups(n)-1,400)] do
    f := InputTextFile(Concatenation("../../search/out/ag_",String(n),"_",String(lo),".txt"));
    for i in [lo..Minimum(lo+399,NrSmallGroups(n))] do
      v := SplitString(ReadLine(f)," \r\n");
      if Int(v[1])<>n or Int(v[2])<>i or not v[3] in ["cyc","ok","big"] then Error("bad row"); fi;
      if v[3]="cyc" then
        if not IsCyclic(SmallGroup(n,i)) then Error("bad cyclic skip"); fi;
        cyc := cyc+1; continue;
      fi;
      s := Int(v[4]);
      if s<n then Error("decrease"); fi;
      if s>n then continue; fi;
      equal := equal+1;
      g := SmallGroup(n,i);
      A := Image(IsomorphismPcGroup(AutomorphismGroup(g)));
      id := IdGroup(A);
      if id<>[Int(v[5]),Int(v[6])] or Size(A)<>n then Error("wrong edge"); fi;
      B := AutomorphismGroup(A); k := Size(B);
      if id=[n,i] then tag := "fixed";
      elif k>n then tag := "growth";
      elif k=n and IdGroup(Image(IsomorphismPcGroup(B)))=id then tag := "fixed image";
      else Error("unresolved equality"); fi;
      Print("  ",[n,i]," -> ",id," -> ",k," ",tag,"\n");
    od;
    CloseStream(f);
  od;
  if cyc<>1 then Error("cyclic count"); fi;
  Print(n," groups=",NrSmallGroups(n)," noncyclic equal=",equal,"\n");
end;;
for O7n in [4,8,16,32,64,128,256] do O7census(O7n); od;
for O7n in [9,27,81,243,25,125,49,343] do
  O7p := Factors(O7n)[1];
  for O7i in [1..NrSmallGroups(O7n)] do
    O7g := SmallGroup(O7n,O7i);
    if IsCyclic(O7g) then continue; fi;
    O7s := Size(AutomorphismGroup(O7g));
    if O7s=O7p^PValuation(O7s,O7p) then Error("odd candidate"); fi;
  od;
  Print(O7n," groups=",NrSmallGroups(O7n)," odd candidates=0\n");
od;
Print("DONE\n");
QUIT;
