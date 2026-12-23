Read("Lp5c_v1_lib.g");;
# Section 3 control: C2 wr C8, exact a(A) and |A|; then independent census of order 729.
W:=Image(IsomorphismPcGroup(WreathProduct(CyclicGroup(IsPermGroup,2),CyclicGroup(IsPermGroup,8))));;
aW:=VRank(W);
A:=AutSucc(W);
Print("WREATH8 P=",VData(W,aW)," |Z|=",Size(Centre(W))," |A|=",Size(A)," log2=",LogInt(Size(A),2)," pgrp=",IsPGroup(A),"\n");
t0:=Runtime(); aA:=VRank(A);
Print("  a(A)=",aA," ms=",Runtime()-t0,"\n");
cnt:=0; eq:=[];
for i in [1..NrSmallGroups(729)] do
  P:=SmallGroup(729,i);
  if NilpotencyClassOfGroup(P)>=3 and IsSubgroup(FrattiniSubgroup(P),Omega(Centre(P),3,1)) then
    a:=VRank(P);
    if a>=RankPGroup(P)*RankPGroup(Centre(P)) then
      cnt:=cnt+1;
      B:=AutomorphismGroup(P);
      if IsPGroup(B) then
        B:=Image(IsomorphismPcGroup(B));
        if VGreedy(B,6)<=a then
          aB:=VRank(B);
          if aB<=a then Add(eq,i); Print("EQ ",[729,i]," ",VData(P,a)," ",VData(B,aB),"\n"); fi;
        fi;
      fi;
    fi;
  fi;
od;
Print("CENSUS 729 autcalls=",cnt," eq=",eq,"\n");
Print("DONE\n");
