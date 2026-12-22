SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
start8:=NanosecondsSinceEpoch();;
W8:=Y->ClosureGroup(FrattiniSubgroup(FrattiniSubgroup(Y)),CommutatorSubgroup(FrattiniSubgroup(Y),Y));;
TestI8:=function(Y,s)
 local ms,fs,H,F,J,A,B,L,k,O,j,P,T;
 if RankPGroup(Y)>3 then return; fi;
 ms:=MaximalSubgroups(Y);
 if RankPGroup(Y)=2 then
   for J in ms do
     Assert(0,IsSubgroup(FrattiniSubgroup(J),W8(Y)));
     s[1]:=s[1]+1;
     if not IsSubgroup(FrattiniSubgroup(Y),Omega(J,2,1)) then
       s[2]:=s[2]+1; Assert(0,FrattiniSubgroup(J)=W8(Y));
       if IsElementaryAbelian(J) then
         Assert(0,Size(J)<=8);
         if Size(J)=8 then
           s[3]:=s[3]+1;
           Assert(0,not IsAbelian(Y) and IsSubgroup(Centre(Y),FrattiniSubgroup(Y))
                       and IsElementaryAbelian(FrattiniSubgroup(Y)) and Size(DerivedSubgroup(Y))=2);
         fi;
       fi;
     fi;
   od;
 fi;
 fs:=Filtered(ms,H->RankPGroup(H)=2);
 for F in fs do
   if FrattiniSubgroup(Y)=FrattiniSubgroup(F) then
     Assert(0,W8(Y)=W8(F)); s[4]:=s[4]+1;
   fi;
 od;
 for P in Combinations(fs,2) do
   H:=P[1]; F:=P[2]; J:=Intersection(H,F);
   A:=FrattiniSubgroup(H); B:=FrattiniSubgroup(F);
   if A=B or not IsSubgroup(A,CommutatorSubgroup(Y,H)) or not IsSubgroup(B,CommutatorSubgroup(Y,F)) then continue; fi;
   L:=Intersection(A,B); s[5]:=s[5]+1;
   Assert(0,ClosureGroup(A,B)=J and FrattiniSubgroup(Y)=J and IsSubgroup(L,DerivedSubgroup(Y)));
   Assert(0,AbelianInvariants(Y/L)=[4,4] and AbelianInvariants(F/L)=[2,4]);
   O:=Omega(J,2,1);
   Assert(0,Omega(H,2,1)=O and Omega(F,2,1)=O and Omega(Y,2,1)=O);
   if IsSubgroup(B,O) then Assert(0,Omega(B,2,1)=O); fi;
   if not IsSubgroup(A,O) and not IsSubgroup(B,O) then
     s[6]:=s[6]+1; Assert(0,W8(H)=W8(F) and W8(F)=FrattiniSubgroup(J));
     if Size(H)>=16 and IsElementaryAbelian(J) then
       s[7]:=s[7]+1;
       Assert(0,Size(H)=16 and DerivedSubgroup(H)=L and DerivedSubgroup(F)=L);
     fi;
   fi;
 od;
end;;
BatchI8:=function(n,ids)
 local s,k,i;
 k:=0; s:=List([1..7],i->0);
 for i in ids do
   if NanosecondsSinceEpoch()-start8>300000000000 then Print("time cap at ",n," ",i,"\n"); break; fi;
   k:=k+1; TestI8(SmallGroup(n,i),s);
 od;
 Print("order ",n," ids ",k," ",s,"\n");
end;;
Print("maximalJ outsideInvolution elementaryRank3 IAExtension pairedMaximals activePair terminalPair\n");
for n in [16,32,64,128,256,512] do
 if n<=64 then ids:=[1..NrSmallGroups(n)];
 elif n=128 then ids:=List([0..232],i->1+10*i);
 elif n=256 then ids:=List([0..265],i->1+211*i);
 else ids:=List([0..240],i->1+43081*i); fi;
 BatchI8(n,ids);
od;
Print("index2 complete\n");
QUIT;
