Read("Lp5c_v1_lib.g");;
# Independent census at order 128 (and 64 for training): minimal filters only
# (class >= 3, Omega1(Z) <= Phi, Aut a 2-group), then exact rank comparison.
Census:=function(n)
  local i,P,a,A,aA,cnt,eq;
  cnt:=0; eq:=[];
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i);
    if NilpotencyClassOfGroup(P)>=3 and IsSubgroup(FrattiniSubgroup(P),Omega(Centre(P),2,1)) then
      a:=VRank(P);
      if a>=RankPGroup(P)*RankPGroup(Centre(P)) then
        cnt:=cnt+1;
        A:=AutomorphismGroup(P);
        if IsPGroup(A) then
          A:=Image(IsomorphismPcGroup(A));
          if VGreedy(A,6)<=a then
            aA:=VRank(A);
            if aA<a then Print("DROP?! ",[n,i],"\n"); fi;
            if aA=a then Add(eq,i); Print("EQ ",[n,i]," ",VData(P,a)," ",VData(A,aA),"\n"); fi;
          fi;
        fi;
      fi;
    fi;
  od;
  Print("CENSUS ",n," autcalls=",cnt," eq=",eq,"\n");
end;;
Census(64);
Census(128);
Print("DONE\n");
