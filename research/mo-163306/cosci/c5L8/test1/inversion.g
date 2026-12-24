# For K generated only in part by involutions, test the inversion
# assertion on the maximal possible D for each pair (M,y).
InversionTest:=function(n,ids)
 local count,k,i,t,m,a,ab,ker,d,z,y,h;
 count:=[0,0,0,0];
 for i in ids do
  if IsInt(i) then k:=SmallGroup(n,i);else k:=i;fi;
  t:=Omega(k,2,1);
  for m in MaximalSubgroups(k) do
   if IsSubgroup(m,t) or Maximum(AbelianInvariants(m))<4 then continue;fi;
   a:=Omega(m,2,1);
   ab:=ClosureGroup(a,DerivedSubgroup(m));
   ker:=Subgroup(m,Filtered(AsList(m),z->z^2 in ab));
   h:=Intersection(m,t);
   for y in Filtered(AsList(k),z->Order(z)=2 and not z in m) do
    d:=Subgroup(m,Filtered(AsList(m),z->Comm(z,y) in ab));
    count[1]:=count[1]+1;
    Assert(0,ForAll(GeneratorsOfGroup(h),z->z*z^y in ab));
    Assert(0,IsSubgroup(ker,Intersection(d,h)));
    if not IsSubgroup(ker,d) then
     count[2]:=count[2]+1;
     Assert(0,t<>k);
     if Index(m,d)=4 then count[3]:=count[3]+1;fi;
    fi;
    if not IsSubgroup(ker,h) then count[4]:=count[4]+1;fi;
   od;
  od;
 od;
 Print("inversion ",n," ",count,"\n");
end;;
