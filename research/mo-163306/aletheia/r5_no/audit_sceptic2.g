SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
start:=Runtime();;
bad_sq:=[];;
bad_gen:=[];;
# Order 256: cyclic squares with derived subgroup outside the squares,
# and two-generated groups with G' not inside G^2.
n:=256;;
N:=NrSmallGroups(n);;
Print("Nr ",N,"\n");
for i in [1..N] do
  if Runtime()-start>420000 then
    Print("budget at i=",i,"\n");
    break;
  fi;
  GG:=SmallGroup(n,i);
  SS:=Agemo(GG,2,1);
  DD:=DerivedSubgroup(GG);
  if not IsTrivial(SS) and IsCyclic(SS) and not IsSubset(SS,DD) then
    Add(bad_sq,[i,Size(DD),Size(SS),RankPGroup(GG)]);
    if Length(bad_sq)<=3 then Print("cyclic-square counterex ",bad_sq[Length(bad_sq)],"\n"); fi;
  fi;
  if RankPGroup(GG)<=2 and not IsSubset(SS,DD) then
    Add(bad_gen,[i,Size(DD),Size(SS)]);
    if Length(bad_gen)<=3 then Print("2-gen counterex ",bad_gen[Length(bad_gen)],"\n"); fi;
  fi;
od;
Print("done i-scan bad_sq=",Length(bad_sq)," bad_gen=",Length(bad_gen)," runtime=",Runtime()-start,"\n");

# Order 128, any rank: groups with G' not <= G^2.
bad128:=[];;
for i in [1..NrSmallGroups(128)] do
  GG:=SmallGroup(128,i);
  SS:=Agemo(GG,2,1);
  if not IsSubset(SS,DerivedSubgroup(GG)) then
    Add(bad128,[i,RankPGroup(GG),Size(DerivedSubgroup(GG)),Size(SS)]);
  fi;
od;
Print("order128 G' not<=G2 count ",Length(bad128)," sample ",bad128{[1..Minimum(5,Length(bad128))]},"\n");
QUIT;
