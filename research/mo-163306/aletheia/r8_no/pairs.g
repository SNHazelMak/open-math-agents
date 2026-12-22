SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
started8:=NanosecondsSinceEpoch();;
WPair8:=function(H)
 local B;
 B:=FrattiniSubgroup(H);
 return ClosureGroup(FrattiniSubgroup(B),CommutatorSubgroup(B,H));
end;;
CheckPair8:=function(X,H,F,s)
 local J,K,L,WH,WF,f,S,h,upper,O,bad,Z,v;
 J:=FrattiniSubgroup(H); K:=FrattiniSubgroup(F);
 if J=K or not IsSubgroup(F,J) or not IsSubgroup(K,CommutatorSubgroup(X,F))
      or not IsSubgroup(J,CommutatorSubgroup(X,H)) or ClosureGroup(H,F)<>X then return; fi;
 L:=Intersection(J,K); WH:=WPair8(H); WF:=WPair8(F);
 f:=First(GeneratorsOfGroup(F),f->not f^2 in J);
 Assert(0,f<>fail and J=Intersection(H,F) and Index(J,L)=2 and Index(K,L)=2);
 s[1]:=s[1]+1;
 Assert(0,IsSubgroup(WH,DerivedSubgroup(F)) and IsSubgroup(WH,CommutatorSubgroup(J,F)));
 Assert(0,IsSubgroup(WF,CommutatorSubgroup(K,X)));
 Assert(0,L=ClosureGroup(WH,f^4) and Index(L,WH)<=2 and IsSubgroup(L,WF));
 if not IsAbelian(H) then s[2]:=s[2]+1; fi;
 if Size(WH)<>Size(WF) or not IsSubgroup(WH,DerivedSubgroup(H))
      or not IsSubgroup(WF,DerivedSubgroup(F)) or not IsSubgroup(L,CommutatorSubgroup(H,X)) then return; fi;
 Z:=ClosureGroup(K,J); bad:=0;
 if WH=L then
   s[3]:=s[3]+1; Assert(0,WF=L);
 else
   s[4]:=s[4]+1;
   O:=Omega(J,2,1);
   Assert(0,AbelianInvariants(H/WH)=[4,4] and AbelianInvariants(F/WF)=[4,4]);
   Assert(0,Omega(F,2,1)=O and Omega(H,2,1)=O and Omega(K,2,1)=O);
 fi;
 for h in AsList(RightTransversal(H,J)) do
   S:=ClosureGroup(Z,h);
   upper:=ClosureGroup(FrattiniSubgroup(S),CommutatorSubgroup(S,X));
   Assert(0,IsSubgroup(J,upper));
   if WH=L then
     if not h^2 in L then bad:=bad+1; else Assert(0,IsSubgroup(L,upper)); fi;
   else
     if not h in J and h^2 in L then bad:=bad+1; else Assert(0,Omega(S,2,1)=O); fi;
   fi;
 od;
 if WH=L then Assert(0,bad=2); else Assert(0,bad=1); fi;
end;;
BatchPair8:=function(n,ids)
 local i,X,sub,H,F,s,j,k,p,ms;
 s:=List([1..4],x->0); j:=0;
 for i in ids do
   if NanosecondsSinceEpoch()-started8>280000000000 then Print("time cap ",n," ",i,"\n"); break; fi;
   X:=SmallGroup(n,i); j:=j+1;
   if not RankPGroup(X) in [2,3,4] or not ForAny(AbelianInvariants(X),x->x mod 4=0) then continue; fi;
   sub:=Concatenation(EvKernelsToC4(X),List(EvTriples(X)[2],q->q[1]));
   ms:=Filtered(sub,H->RankPGroup(H)=2);
   for p in Combinations(ms,2) do
     CheckPair8(X,p[1],p[2],s); CheckPair8(X,p[2],p[1],s);
   od;
 od;
 Print("order ",n," IDs ",j," ",s,"\n");
end;;
ControlsPair8:=function()
 local s,X,g,h,f,z,H,F,typ;
 for typ in [[8,4,2],[8,8,2],[16,8,2]] do
   X:=AbelianGroup(IsPcGroup,typ);
   g:=SortedList(IndependentGeneratorsOfAbelianGroup(X),{a,b}->Order(a)>Order(b));
   if typ=[8,4,2] then
     H:=Group(g[1]*g[2],g[3]); F:=Group(g[1],g[2]^2);
   else
     H:=Group(g[1],g[2]^2*g[3]); F:=Group(g[2],g[1]^2);
   fi;
   s:=List([1..4],x->0); CheckPair8(X,H,F,s);
   Assert(0,s[1]=1 and s[3]+s[4]=1); Print("control ",typ," ",s,"\n");
 od;
end;;
Print("localPairs nonabelianH commonW splitW\n");
ControlsPair8();
for n in [16,32,64,128,256,512] do
 if n<=64 then ids:=[1..NrSmallGroups(n)];
 elif n=128 then ids:=List([0..125],i->1+18*i);
 elif n=256 then ids:=List([0..112],i->1+491*i);
 else ids:=Union(List([0..120],i->1+85001*i),[3,8,9,91,104,106]); fi;
 BatchPair8(n,ids);
od;
Print("pairs complete\n");
QUIT;
