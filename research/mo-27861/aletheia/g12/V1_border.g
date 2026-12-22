SizeScreen([200,100]);;
for p in [2,3,5,7] do
  n:=p^5; shape:=[]; bad:=[];
  for i in [1..NrSmallGroups(n)] do
    s:=SmallGroup(n,i);
    if NilpotencyClassOfGroup(s)<>3 then continue; fi;
    h:=Centre(s); f:=FrattiniSubgroup(s);
    if Size(h)<>p^2 or Exponent(h)<>p or Size(f)<>p^3 or not IsSubgroup(f,h) then continue; fi;
    if IsAbelian(s/h) then continue; fi;
    Add(shape,i);
    k:=ClosureGroup(Agemo(f,p),CommutatorSubgroup(f,s));
    if k=h then Add(bad,i); fi;
  od;
  Print("p=",p," shape=",shape," counterexamples(Phi^p[Phi,S]=H)=",bad,"\n");
od;
Print("DONE\n"); QUIT;
