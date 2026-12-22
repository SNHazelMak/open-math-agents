SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
start9:=Runtime();;
ActionLayer9:=function()
 local n,V,op,p,q,g,w,k,z1,z2,count,norm,t;
 for n in [1,2] do
   V:=Tuples([0,1]*Z(2),n); op:=Tuples(V,n); count:=[0,0,0,0];
   for g in Tuples(V,4) do
     if Runtime()-start9>65000 then Error("CPU cap in difference tests"); fi;
     if RankMat(g)<>n then continue; fi;
     w:=g[1]; k:=g[2]; z1:=g[3]; z2:=g[4]; count[1]:=count[1]+1;
     for p in Filtered(op,m->w*m=z1 and k*m=z1 and IsZero(z1*m) and IsZero(z2*m)) do
       for q in Filtered(op,m->w*m=z2 and k*m=z2 and IsZero(z1*m) and IsZero(z2*m)) do
         count[2]:=count[2]+1;
         if not ForAny(V,a->IsZero(a*p) and a*q=z1) or
            not ForAny(V,b->b*p=z2 and IsZero(b*q)) then continue; fi;
         count[3]:=count[3]+1;
         Assert(0,IsZero(z1) and IsZero(z2) and IsZero(p) and IsZero(q));
         if n=2 then
           Assert(0,not IsZero(w+k));
           for t in Filtered(Tuples([0,1]*Z(2),2),a->not IsZero(a)) do
              Assert(0,not IsZero(t[1]*(w+k)) or not IsZero(t[2]*(w+k)));
              count[4]:=count[4]+1;
           od;
         fi;
       od;
     od;
   od;
   Print("dimension ",n," spanning tuples / compatible actions / compatible squares / moving J ",count,"\n");
 od;
end;;
Coinvariants9:=function()
 local i,S,P,K,U,L,X,W,nums;
 nums:=[0,0,0];
 for i in [1..NrSmallGroups(32)] do
   if Runtime()-start9>85000 then Error("CPU cap in normal pairs"); fi;
   nums[1]:=nums[1]+1;
   P:=SmallGroup(32,i); S:=NormalSubgroups(P);
   for K in Filtered(S,Y->Size(Y)=4 and IsElementaryAbelian(Y)) do
     U:=CommutatorSubgroup(K,P);
     if Size(U)<>2 then continue; fi;
     nums[2]:=nums[2]+1;
     for W in Filtered(S,Y->IsSubgroup(K,Y)) do
       if ClosureGroup(W,U)=K then
         nums[3]:=nums[3]+1; Assert(0,W=K);
       fi;
     od;
   od;
 od;
 Print("order 32 IDs visited / moving normal planes / full images ",nums,"\n");
end;;
ActionLayer9();
Coinvariants9();
Print("CPU ms ",Runtime()-start9," lastlinear complete\n");
QUIT;
