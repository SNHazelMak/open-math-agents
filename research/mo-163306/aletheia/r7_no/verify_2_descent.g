SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
if not IsBound(orders) then orders:=[16,32,64,128,256]; fi;
if not IsBound(lo) then lo:=1; fi;
if not IsBound(hi) then hi:=NumberSmallGroups(256); fi;
TestRankTwo:=function(n)
  local i,X,J,A,p,H,F,h,f,T,S,start,top;
  S:=[0,0,0,0]; start:=NanosecondsSinceEpoch(); top:=Minimum(hi,NumberSmallGroups(n));
  for i in [lo..top] do
    if NanosecondsSinceEpoch()-start>360000000000 then Print("resume ",n," at ",i,"\n"); break; fi;
    X:=SmallGroup(n,i); S[1]:=S[1]+1;
    if RankPGroup(X)<>2 then continue; fi;
    S[2]:=S[2]+1; J:=FrattiniSubgroup(X);
    A:=Filtered(MaximalSubgroups(X),a->RankPGroup(a)=2 and
      IsSubgroup(FrattiniSubgroup(a),CommutatorSubgroup(a,X)));
    for p in Combinations(A,2) do
      H:=p[1]; F:=p[2]; h:=FrattiniSubgroup(H); f:=FrattiniSubgroup(F);
      if h=f then continue; fi;
      S[3]:=S[3]+1; if IdGroup(H)=IdGroup(F) then S[4]:=S[4]+1; fi;
      Assert(0,J=Intersection(H,F) and J=ClosureGroup(h,f));
      Assert(0,AbelianInvariants(X/h)=[2,4] and AbelianInvariants(X/f)=[2,4]);
      Assert(0,IsCyclic(H/f) and IsCyclic(F/h));
      Assert(0,AbelianInvariants(X/Intersection(h,f))=[4,4]);
      T:=Subgroup(X,Filtered(Elements(X),x->x^2=One(X)));
      Assert(0,Size(T)>1 and IsSubgroup(J,T) and T=Omega(H,2,1) and T=Omega(F,2,1));
      Assert(0,RankPGroup(H/T)<=2 and RankPGroup(F/T)<=2);
    od;
  od;
  Print(n," [groups, rank two, qualified unordered pairs, isomorphic pairs] ",S,"\n");
end;;
for n in orders do TestRankTwo(n); od;
QUIT;
