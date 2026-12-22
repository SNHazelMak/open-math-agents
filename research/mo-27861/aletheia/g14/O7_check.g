# Run from g14. Each completed pair is checkpointed; remove O7_check_pairs.out for a fresh run.
SizeScreen([256,100]);;
O7probe := function()
  local l,n,i,I,w,u,j,ZI,a,r,z,h,h0,A,M,m,q,groups,Z,file,seen,line,row,
        name,key,fmt,cnt,cand,total,basic;
  groups := [[2],[4],[8],[16],[32],[2,2],[2,4],[4,4],[2,8],[4,8],[8,8],[2,2,2]];
  fmt := v -> JoinStringsWithSeparator(List(v,String),",");
  file := "O7_check_pairs.out";
  seen := rec();
  if IsExistingFile(file) then
    for line in SplitString(StringFile(file),"\r\n") do
      if line="" then continue; fi;
      row := SplitString(line," ");
      if Length(row)<>9 then Error("partial checkpoint ",line); fi;
      key := JoinStringsWithSeparator(row{[1..3]},"_");
      if IsBound(seen.(key)) then Error("duplicate ",key); fi;
      seen.(key) := row;
    od;
  fi;
  total := 0;
  for l in [3..7] do
    n := 2^l; cnt := 0; cand := 0; basic := 0;
    for i in [1..NrSmallGroups(n)] do
      I := SmallGroup(n,i);
      if IsAbelian(I) then continue; fi;
      basic := basic+1;
      ZI := Centre(I); u := Size(ZI); j := Log(n/u,2);
      w := AbelianInvariants(I); A := fail;
      for z in groups do
        a := Log(Maximum(z),2); r := Length(z);
        if n*Product(z) < 512 or Exponent(ZI) > 2^a then continue; fi;
        h := Product(w,x -> Product(z,y -> Gcd(x,y)));
        h0 := Maximum(h,2^(a+r*Length(w)-1));
        if h0*2^j > 256 then continue; fi;
        name := fmt(z); key := Concatenation(String(n),"_",String(i),"_",name);
        if IsBound(seen.(key)) then
          row := seen.(key); Unbind(seen.(key));
          if List(row{[4..6]},Int)<>[u,h,h0] then Error("changed data"); fi;
          m := Int(row[8]); q := Int(row[9]);
        else
          if A=fail then
            A := Size(AutomorphismGroup(I));
            M := AbelianInvariantsMultiplier(I);
          fi;
          Z := AbelianGroup(z);
          m := Product(M,x -> Product(z,y -> Gcd(x,y)));
          q := A * Size(AutomorphismGroup(Z));
          AppendTo(file,n," ",i," ",name," ",u," ",h," ",h0," ",A," ",m," ",q,"\n");
        fi;
        cnt := cnt+1;
        if q<256*m then cand := cand+1; fi;
      od;
    od;
    Print(n," groups=",NrSmallGroups(n)," nonabelian=",basic," pairs=",cnt," candidates=",cand,"\n");
    total := total+cnt;
  od;
  if RecNames(seen)<>[] then Error("unexpected records"); fi;
  Print("DONE pairs=",total,"\n");
end;;
O7probe();
QUIT;
