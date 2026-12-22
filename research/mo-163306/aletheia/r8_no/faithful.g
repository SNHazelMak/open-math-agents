SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
start8:=NanosecondsSinceEpoch();;
Action8:=function(P,N,G,s)
 local F,X,A,Y,U,H,J,M,D,us,c,a,b,j,z,im,ker,di,k,L,B,h,ok;
 F:=DerivedSubgroup(N); X:=DerivedSubgroup(P); A:=List(G,DerivedSubgroup);
 if not ForAll(A,g->Index(g,F)=2) then return; fi;
 s[1]:=s[1]+1;
 Y:=ClosureGroup(A[1],A[2]); Assert(0,IsSubgroup(Y,A[3]) and IsSubgroup(F,CommutatorSubgroup(Y,P)));
 Assert(0,Index(Y,F) in [2,4] and Index(X,Y)<=2);
 us:=List(G,g->First(GeneratorsOfGroup(g),x->not x in N));
 ker:=List(us,u->Filtered(Elements(N),z->Comm(z,u) in F));
 if Index(Y,F)=2 then
   s[2]:=s[2]+1; Assert(0,Length(Set(ker))=3);
 else
   s[3]:=s[3]+1; Assert(0,Length(Set(ker))=1 and Length(Set(A))=3 and IsElementaryAbelian(Y/F));
 fi;
 for M in EvKernelsToC4(P) do
   if ClosureGroup(M,N)<>P then continue; fi;
   H:=DerivedSubgroup(M); J:=Intersection(F,H); U:=ClosureGroup(H,F); D:=Intersection(M,N);
   L:=ClosureGroup(F,CommutatorSubgroup(D,M));
   Assert(0,Index(U,L)<=2 and IsSubgroup(Y,L));
   if Index(Y,F)=2 then
     Assert(0,L=Y and X=U and Index(H,J)<=4);
   elif L=F then
     Assert(0,Index(H,J)<=2);
   else
     s[4]:=s[4]+1; Assert(0,L=Y and IsElementaryAbelian(H/J));
     if RankPGroup(H)=2 then
       s[5]:=s[5]+1;
       Assert(0,J=FrattiniSubgroup(H) and U=Y and U=X);
       if RankPGroup(F)=2 and Size(F)=Size(H) and FrattiniSubgroup(F)<>J then
         s[6]:=s[6]+1;
         Assert(0,Length(Set(A,g->Size(FrattiniSubgroup(g))))>1);
       fi;
     fi;
   fi;
 od;
end;;
SweepF8:=function(n,ids)
 local s,i,P,tt,tr,k;
 s:=List([1..6],x->0); k:=0;
 for i in ids do
   if NanosecondsSinceEpoch()-start8>320000000000 then Print("time cap before ",n," ",i,"\n"); break; fi;
   k:=k+1; P:=SmallGroup(n,i);
   if not RankPGroup(P) in [3,4] or not ForAny(AbelianInvariants(P),x->x mod 4=0) then continue; fi;
   tt:=EvTriples(P);
   for tr in tt[2] do Action8(P,tr[1],tt[1]{tr[2]},s); od;
 od;
 Print("order ",n," ids ",k," ",s,"\n");
end;;
Print("smallImages commonImage commonKernel movedD rankTwoH asymmetricFrattini\n");
for n in [16,32,64,128,256,512] do
 if n<=64 then ids:=[1..NrSmallGroups(n)];
 elif n=128 then ids:=Union(List([0..115],i->1+20*i),[696,1614,1615]);
 elif n=256 then ids:=List([0..110],i->1+503*i);
 else ids:=Union(List([0..130],i->1+80021*i),[3,8,9,91,104,106]); fi;
 SweepF8(n,ids);
od;
Q8check:=function()
 local Q,aut,Z;
 Q:=QuaternionGroup(IsPcGroup,8); aut:=AutomorphismGroup(Q);
 Assert(0,Size(aut)=24 and Size(DerivedSubgroup(SylowSubgroup(aut,2)))=2);
 Print("Q8 automorphism check passed\n");
end;;
Q8check();
Print("faithful complete\n");
QUIT;
