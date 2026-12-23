# Filter cyclic extensions for the second factor before building any P.
O6Factors := function(n)
  local i,x,u,y,r,v,a,f,out;
  out:=[];
  for i in [1..NumberSmallGroups(n)] do
    x:=SmallGroup(n,i);
    if RankPGroup(x)>2 or NilpotencyClassOfGroup(x)<3 then continue; fi;
    for u in EvKernelsToC4(x) do
      y:=ClosureGroup(u,FrattiniSubgroup(x));
      r:=Omega(Centre(x),2,1);
      if not IsSubset(u,r) or Size(Intersection(Omega(Centre(y),2,1),u))<>2*Size(r) then continue; fi;
      f:=Index(DerivedSubgroup(x),DerivedSubgroup(y));
      a:=[i,f,AbelianInvariants(x),AbelianInvariants(y),AbelianInvariants(Centre(x)),
        AbelianInvariants(Intersection(Centre(y),u)),Size(DerivedSubgroup(x)),NilpotencyClassOfGroup(x)];
      AddSet(out,a);
    od;
  od;
  Print(n,": ",Length(out),"; X'/Y' ratios ",Collected(List(out,a->a[2])),
    "; ratio >=4 ",Filtered(out,a->a[2]>=4),"\n");
end;
