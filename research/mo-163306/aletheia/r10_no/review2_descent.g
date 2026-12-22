SizeScreen([4000,24]);;
SmallDescent:=function()
  local n,i,G,subs,K,J,C,T,F,H,cases,common,pr;
  for n in [16,32,64] do
    cases:=0; common:=0;
    for i in [1..NrSmallGroups(n)] do
      G:=SmallGroup(n,i);
      subs:=Filtered(NormalSubgroups(G),x->Size(x)=4);
      for K in subs do for J in subs do
        C:=Intersection(K,J);
        if Size(C)<>2 then continue; fi;
        T:=ClosureGroup(K,J);
        if not IsSubgroup(C,FrattiniSubgroup(T)) or not IsSubgroup(C,CommutatorSubgroup(T,G))
          then Error("central elementary section"); fi;
        cases:=cases+1;
      od; od;
      if n=64 then
        subs:=Filtered(NormalSubgroups(G),x->Size(x)=16 and Size(FrattiniSubgroup(x))=2);
        for F in subs do for H in subs do
          if Size(Intersection(F,H))<>4 then continue; fi;
          C:=FrattiniSubgroup(F);
          if C<>FrattiniSubgroup(H) or not IsSubgroup(C,CommutatorSubgroup(F,H)) then continue; fi;
          if FrattiniSubgroup(G)<>C then Error("common derived Frattini"); fi;
          common:=common+1;
        od; od;
      fi;
    od;
    Print(n," normal pairs=",cases," common Frattini products=",common,"\n");
  od;
  Print("DONE review2_descent.g\n");
end;;
SmallDescent();
QUIT;
