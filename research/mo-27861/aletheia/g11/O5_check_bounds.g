SizeScreen([180,40]);;
Print("GAP ",GAPInfo.Version,"\n");
RunBounds5:=function()
  local n,i,K,Q,two,odd,X,p,bad,eligible,all,c,cnt;
  two:=[]; odd:=[]; all:=0; c:=0; cnt:=0;
  for n in [2..127] do
    for i in [1..NrSmallGroups(n)] do
      all:=all+1;
      if IsPrimePowerInt(n) then continue; fi;
      K:=SmallGroup(n,i);
      if not IsTrivial(Centre(K)) then continue; fi;
      c:=c+1;
      if n<=63 then
        cnt:=cnt+1;
        Q:=K/Last(LowerCentralSeries(K));
        if not IsAbelian(SylowSubgroup(Q,2)) then Add(two,[n,i]); fi;
      fi;
      if ForAll(AbelianInvariants(K),x->x mod 2=1) then
        Add(odd,[n,i,Size(AutomorphismGroup(K))]);
      fi;
    od;
  od;
  Print("groups 2..127, centreless, centreless through 63: ",[all,c,cnt],"\n");
  Print("nonabelian 2-part of nilpotent quotient up to 63: ",two,"\n");
  Print("odd abelianization (n,i,|Aut|) through 127: ",odd,"\n");
  Print("complete among them: ",Filtered(odd,x->x[1]=x[3]),"\n");
  eligible:=[]; bad:=[];
  for n in [9,27,81,25,49] do
    p:=FactorsInt(n)[1];
    for i in [1..NrSmallGroups(n)] do
      X:=SmallGroup(n,i);
      if IsCyclic(X) then continue; fi;
      Add(eligible,[n,i]);
      if ForAll(FactorsInt(Size(AutomorphismGroup(X))),x->x=p) then Add(bad,[n,i]); fi;
    od;
  od;
  Print("noncyclic odd p-groups through 85: ",Length(eligible),", with p-group Aut: ",bad,"\nDONE\n");
end;;
RunBounds5();
QUIT;
