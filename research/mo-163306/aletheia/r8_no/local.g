SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
start8:=NanosecondsSinceEpoch();;
Local8:=function(P,s)
 local X,H,T,L,c,A,S,W,j,k,f,a,z,t,cs;
 X:=DerivedSubgroup(P);
 if Size(X)<4 then return; fi;
 for H in Concatenation([X],MaximalSubgroups(X)) do
   if Size(H)<4 or not IsNormal(P,H) or RankPGroup(H)<>2 then continue; fi;
   s[1]:=s[1]+1;
   T:=FrattiniSubgroup(H);
   if Size(T)>1 then s[2]:=s[2]+1; fi;
   Assert(0,IsSubgroup(T,CommutatorSubgroup(X,H)));
   L:=ClosureGroup(FrattiniSubgroup(T),CommutatorSubgroup(T,H));
   Assert(0,L=ClosureGroup(FrattiniSubgroup(T),CommutatorSubgroup(T,X)));
   if H=X and IsElementaryAbelian(T) and IsSubgroup(Centre(H),T) then
     s[3]:=s[3]+1;
     if not IsAbelian(H) then
       s[4]:=s[4]+1;
       Assert(0,Size(T)<=4 and DerivedSubgroup(H)=CommutatorSubgroup(T,P) and Size(DerivedSubgroup(H))=2);
     else
       if Size(T)=4 then
         Assert(0,AbelianInvariants(H)=[4,4]); s[5]:=s[5]+1;
       fi;
     fi;
   fi;
   if H=X then continue; fi;
   c:=First(GeneratorsOfGroup(X),x->not x in H); S:=FrattiniSubgroup(X);
   Assert(0,S=ClosureGroup(T,c^2));
   W:=ClosureGroup(FrattiniSubgroup(S),CommutatorSubgroup(S,X));
   Assert(0,W=ClosureGroup(L,c^4));
   if S<>T then
     s[6]:=s[6]+1;
     if not c^4 in L then
       Assert(0,Omega(S,2,1)=Omega(T,2,1)); s[7]:=s[7]+1;
     fi;
     if Size(L)>1 then s[8]:=s[8]+1; fi;
   fi;
 od;
end;;
Batch8:=function(n,ids)
 local s,i,k,P;
 s:=List([1..8],x->0); k:=0;
 for i in ids do
   if NanosecondsSinceEpoch()-start8>330000000000 then Print("time cap before ",n," ",i,"\n"); break; fi;
   k:=k+1; P:=SmallGroup(n,i); Local8(P,s);
 od;
 Print("order ",n," ids ",k," ",s,"\n");
end;;
Print("normalH Tnontrivial centralElementaryTInDerived nonabelianDerived C4square extraSquare noSplit nontrivialLwithExtra\n");
for n in [16,32,64,128,256,512] do
 if n<=128 then ids:=[1..NrSmallGroups(n)];
 elif n=256 then ids:=List([0..2438],i->1+23*i);
 else ids:=List([0..2617],i->1+4009*i); fi;
 Batch8(n,ids);
od;
Print("local complete\n");
QUIT;
