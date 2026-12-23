Read("Lp5c_v1_lib.g");;
# Independent pass over all d=2 groups of order 512 (IDs 2..2044), minimal filters.
Print("RANKS ",List([1,2,2044,2045,60903,60904],i->RankPGroup(SmallGroup(512,i))),"\n");
cnt:=0; eq:=[]; t0:=Runtime();
for i in [2..2044] do
  P:=SmallGroup(512,i);
  if RankPGroup(P)<>2 then Print("RANKRANGE ",i,"\n"); fi;
  if NilpotencyClassOfGroup(P)>=3 and IsSubgroup(FrattiniSubgroup(P),Omega(Centre(P),2,1)) then
    r:=RankPGroup(Centre(P));
    a:=VRank(P);
    if a>=2*r and a<=LogInt(Size(FrattiniSubgroup(P)),2)+1 then
      cnt:=cnt+1;
      A:=AutomorphismGroup(P);
      if IsPGroup(A) then
        A:=Image(IsomorphismPcGroup(A));
        if VGreedy(A,6)<=a then
          aA:=VRank(A);
          if aA<a then Print("DROP?! ",i,"\n"); fi;
          if aA=a then Add(eq,i); Print("EQ ",i," ",VData(P,a)," ",VData(A,aA),"\n"); fi;
        fi;
      fi;
    fi;
  fi;
  if i mod 200=0 then Print("AT ",i," autcalls=",cnt," ms=",Runtime()-t0,"\n"); fi;
od;
Print("C512D2 autcalls=",cnt," eq=",eq,"\n");
Print("DONE\n");
