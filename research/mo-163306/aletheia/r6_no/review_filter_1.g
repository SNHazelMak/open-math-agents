SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
filter6:=function()
 local i,P,X,t,C,U,M,H,F,z,J,num,groups,fs,tot,started,N;
 num:=0; fs:=[];groups:=[];tot:=0;started:=Runtime();
 for i in [1..NrSmallGroups(128)] do
   P:=SmallGroup(128,i);
   if AbelianInvariants(P)<>[2,2,4] then continue;fi;
   X:=DerivedSubgroup(P); num:=num+1;
   if not IsAbelian(X) or Size(X)<>8 then Error("X");fi;
   C:=List(RightCosets(P,X),Representative);
   for t in Filtered(C,t->not t^2 in X) do
     N:=ClosureGroup(X,t); F:=DerivedSubgroup(N);
     Add(fs,Size(F));
     if RankPGroup(F)<>2 then continue;fi;
     U:=Filtered(C,z->z^2 in X and not z in N);
     for J in Combinations(U,2) do
       M:=ClosureGroup(X,Group(J));
       if Size(M)<>32 or ClosureGroup(M,N)<>P then continue;fi;
       H:=DerivedSubgroup(M);
       if RankPGroup(H)=2 then
         tot:=tot+1;
         AddSet(groups,i);
         if tot=1 then Print("hit ",i," ",GeneratorsOfGroup(M)," ",GeneratorsOfGroup(N)," quotients=",List([M,N],K->AbelianInvariants(FactorGroup(P,K)))," derived=",List([H,F],AbelianInvariants)," |X|=",Size(X)," |MN|=",Size(ClosureGroup(M,N))," kernels=",List([M,N],IdGroup),"\n");fi;
       fi;
     od;
   od;
 od;
 Print("128 groups=",num," F sizes over generating cosets=",Collected(fs)," d2 (with repetitions)=",tot," pairs=",tot/6," groups=",groups," ms=",Runtime()-started,"\n");
end;;
filter6();;
QUIT;
