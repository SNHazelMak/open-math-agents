SizeScreen([200,100]);;
for p in [3,5,7] do
  n:=p^5; res:=[];
  for i in [3..16] do
    if i>NrSmallGroups(n) then continue; fi;
    s:=SmallGroup(n,i);
    if NilpotencyClassOfGroup(s)<>3 then continue; fi;
    h:=Centre(s); f:=FrattiniSubgroup(s);
    if Size(h)<>p^2 or Exponent(h)<>p or Size(f)<>p^3 or not IsSubgroup(f,h) or IsAbelian(s/h) then continue; fi;
    if ClosureGroup(Agemo(f,p),CommutatorSubgroup(f,s))<>h then continue; fi;
    ok1:=IsSubgroup(h,Agemo(s,p));
    ok2:=Exponent(DerivedSubgroup(s))=p;
    g:=MinimalGeneratingSet(s); w:=Comm(g[1],g[2]);
    ok3:=Subgroup(s,[Comm(w,g[1]),Comm(w,g[2])])=h;
    Add(res,[i,ok1,ok2,ok3]);
  od;
  Print("p=",p," ",res,"\n");
od;
Print("DONE\n"); QUIT;
