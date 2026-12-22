SizeScreen([256,100]);;
S1Filter := function()
  local n,i,I,w,C,j,z,u,h,k,m,q,s,stat,d,autz,types,ids;
  types := [[2,4],[2,8],[4,4],[2,16],[4,8]];
  autz := List(types,z->Size(AutomorphismGroup(AbelianGroup(z))));
  for n in [64,128,256] do
    stat := [0,0,0,0,0,0]; ids := [];
    for i in [1..NrSmallGroups(n)] do
      I := SmallGroup(n,i);
      stat[1] := stat[1]+1;
      if RankPGroup(I)>3 or IsAbelian(I) then continue; fi;
      stat[2] := stat[2]+1; C := Centre(I); j := Index(I,C);
      if j>16 then continue; fi;
      stat[3] := stat[3]+1; w := SortedList(AbelianInvariants(I));
      for k in [1..Length(types)] do
        z := types[k];
        if n*Product(z)<2048 or Exponent(C)>Maximum(z) then continue; fi;
        u := ShallowCopy(w); u[Length(u)] := Maximum(Maximum(w),Maximum(z));
        h := Product(u,x->Product(z,y->Gcd(x,y)));
        if j*h>512 then continue; fi;
        stat[4] := stat[4]+1;
        m := AbelianInvariantsMultiplier(I);
        if Lcm(Concatenation(m,[1]))<Exponent(C) then continue; fi;
        stat[5] := stat[5]+1;
        q := Size(AutomorphismGroup(I))*autz[k];
        s := Product(m,x->Product(z,y->Gcd(x,y)));
        if q>=512*s then continue; fi;
        stat[6] := stat[6]+1;
        Add(ids,[n,i,z,w,j,h,m,q,s]);
      od;
    od;
    Print("order=",n," counts=",stat," residual=",ids," runtime_ms=",Runtime(),"\n");
  od;
end;;
S1Filter();;
Print("DONE\n");
QUIT;
