SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
start8:=NanosecondsSinceEpoch();;
late8:=function() return NanosecondsSinceEpoch()-start8>350000000000; end;;
Check8:=function(P,M,N,G,s)
 local H,F,X,D,R,T,J,U,A,S,L,W,v,i,t,c,us,x,y,e,gs,ts,fs,cs,z,a,B,k,j;
 H:=DerivedSubgroup(M); F:=DerivedSubgroup(N); X:=DerivedSubgroup(P);
 D:=Intersection(M,N); R:=ClosureGroup(H,F); J:=Intersection(H,F);
 us:=List(G,g->First(GeneratorsOfGroup(Intersection(M,g)),x->not x in D));
 t:=First(GeneratorsOfGroup(N),x->not x^2 in D);
 cs:=List(us,x->Comm(x,t)); gs:=List(G,DerivedSubgroup);
 s[1]:=s[1]+1;
 Assert(0,IsSubgroup(R,CommutatorSubgroup(D,P)) and IsSubgroup(R,FrattiniSubgroup(X))
     and IsSubgroup(R,CommutatorSubgroup(X,P)) and Index(X,R)<=4);
 Assert(0,ClosureGroup(R,cs)=X and Product(cs) in R);
 for i in [1..3] do
   Assert(0,IsSubgroup(gs[i],F) and cs[i] in gs[i] and IsSubgroup(ClosureGroup(R,cs[i]),gs[i]));
   Assert(0,ClosureGroup(F,List(GeneratorsOfGroup(N),x->Comm(x,us[i])))=gs[i]);
 od;
 if ForAll(gs,a->a<>F) then s[2]:=s[2]+1; fi;
 if IdGroup(M)=IdGroup(N) then s[3]:=s[3]+1; fi;
 if Length(Set(G,IdGroup))=1 then s[4]:=s[4]+1; fi;
 T:=FrattiniSubgroup(H);
 if T<>FrattiniSubgroup(F) or not IsSubgroup(T,CommutatorSubgroup(X,R)) then return; fi;
 s[5]:=s[5]+1;
 if RankPGroup(H)=2 and RankPGroup(F)=2 then s[6]:=s[6]+1; fi;
 if Size(T)>1 then s[7]:=s[7]+1; fi;
 L:=ClosureGroup(FrattiniSubgroup(T),CommutatorSubgroup(T,H));
 Assert(0,L=ClosureGroup(FrattiniSubgroup(T),CommutatorSubgroup(T,X))
      and L=ClosureGroup(FrattiniSubgroup(T),CommutatorSubgroup(T,F)));
 Assert(0,FrattiniSubgroup(R)=T);
 for i in [1..3] do
   c:=cs[i]; A:=gs[i]; S:=FrattiniSubgroup(A);
   Assert(0,S=ClosureGroup(T,c^2) and Index(S,T)<=2 and IsSubgroup(T,DerivedSubgroup(A)));
   Assert(0,IsSubgroup(T,CommutatorSubgroup(S,G[i])));
   W:=ClosureGroup(FrattiniSubgroup(S),CommutatorSubgroup(S,A));
   Assert(0,W=ClosureGroup(L,c^4));
   if S<>T then
     s[8]:=s[8]+1;
     if not c^4 in L then
       Assert(0,Omega(S,2,1)=Omega(T,2,1)); s[9]:=s[9]+1;
     fi;
   fi;
   if IsSubgroup(Centre(P),T) and IsSubgroup(T,CommutatorSubgroup(R,P)) then
     Assert(0,IsTrivial(CommutatorSubgroup(R,X)) and IsSubgroup(T,DerivedSubgroup(X)));
     Assert(0,Product(List(cs,x->x^2)) in T);
   fi;
 od;
 if ForAll(cs,x->not x^2 in T) then Assert(0,Index(X,R)=4); s[10]:=s[10]+1; fi;
end;;
Sweep8:=function(n,ids,cap)
 local P,ms,tt,tr,M,N,G,s,k,m,i,j;
 s:=List([1..10],x->0); k:=0;
 for i in ids do
   if late8() then Print("time cap before ",n," ",i,"\n"); break; fi;
   k:=k+1; P:=SmallGroup(n,i);
   if RankPGroup(P)<3 or RankPGroup(P)>4 or not ForAny(AbelianInvariants(P),x->x mod 4=0) then continue; fi;
   ms:=EvKernelsToC4(P); tt:=EvTriples(P); m:=0;
   for tr in tt[2] do
     N:=tr[1]; G:=tt[1]{tr[2]};
     for M in ms do
       if m=cap then break; fi;
       if ClosureGroup(M,N)=P then Check8(P,M,N,G,s); m:=m+1; fi;
     od;
     if m=cap then break; fi;
   od;
 od;
 Print("order ",n," ids visited ",k," ",s,"\n");
end;;
Print("marks faithful isoKernels isoOvers FC-like rankTwo nontrivialT extraSquare noSplit allExtra\n");
for n in [16,32,64,128,256,512] do
 if n<=64 then ids:=[1..NrSmallGroups(n)];
 elif n=128 then ids:=Union(List([0..211],i->1+11*i),[696,1614,1615]);
 elif n=256 then ids:=Union(List([0..253],i->1+221*i),[10313]);
 else ids:=Union(List([0..233],i->1+45001*i),[3,8,9,91,104,106]); fi;
 Sweep8(n,ids,4);
od;
Print("screen complete\n");
QUIT;
