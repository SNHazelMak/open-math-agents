SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
low:=function(h,r) local s; s:=LowerCentralSeriesOfGroup(h); if Length(s)<r then return TrivialSubgroup(h); fi; return s[r]; end;;
cnt:=[0,0,0,0];; st:=Runtime();;
for n in [16,32,64] do for i in [1..NumberSmallGroups(n)] do
  if Runtime()-st>240000 then break; fi;
  g:=SmallGroup(n,i); if IsAbelian(g) then continue; fi;
  mx:=Filtered(MaximalSubgroups(g),x->Index(g,x)=2);
  ab:=Filtered(NormalSubgroups(g),IsAbelian);
  for r in [2..NilpotencyClassOfGroup(g)] do
    gr:=low(g,r);
    for b in ab do
      f:=Centralizer(g,b);
      for p in Combinations(mx,2) do
        if IsSubgroup(p[1],f) or IsSubgroup(p[2],f) then continue; fi;
        if Intersection(p[1],f)=Intersection(p[2],f) then continue; fi;
        k:=NormalClosure(g,ClosureGroup(low(p[1],r),low(p[2],r)));
        cnt[1]:=cnt[1]+1;
        if IsSubgroup(k,gr) then continue; fi;
        cnt[2]:=cnt[2]+1;
        d:=Intersection(p[1],p[2]);
        x:=b; for t in [1..r-1] do x:=CommutatorSubgroup(x,g); od;
        if not (IsSubgroup(d,b) and IsSubgroup(low(d,r),x) and IsSubgroup(k,x)) then cnt[3]:=cnt[3]+1; Print("FAIL ",[n,i,r],"\n"); fi;
        # (25) with N = any maximal containing f? use N maximal with G=NB, F<=N
        for nn in mx do
          if IsSubgroup(nn,b) or not IsSubgroup(nn,Intersection(f,ClosureGroup(p[1],p[2]))) then continue; fi;
          for a in [p[1],p[2],d] do
            if low(a,r)<>ClosureGroup(low(Intersection(a,nn),r),x) then cnt[4]:=cnt[4]+1; Print("FAIL25 ",[n,i,r],"\n"); fi;
          od;
        od;
      od;
    od;
  od;
od; od;
Print("indep24 ",cnt," ms ",Runtime()-st,"\n");
QUIT;
