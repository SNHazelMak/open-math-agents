SizeScreen([180,40]);;
Print("GAP ",GAPInfo.Version,"\n");
# (a) cited fact: noncyclic p-group with nilpotent Aut has p-group Aut
RunHelle := function()
  local n,i,X,A,cnt,bad,p;
  cnt:=0; bad:=[];
  for n in [4,8,16,32,64,9,27,81,243,25,125,625,49,343] do
    p:=FactorsInt(n)[1];
    for i in [1..NrSmallGroups(n)] do
      X:=SmallGroup(n,i);
      if IsCyclic(X) then continue; fi;
      A:=AutomorphismGroup(X);
      if IsNilpotentGroup(A) then
        cnt:=cnt+1;
        if not ForAll(Set(FactorsInt(Size(A))),x->x=p) then Add(bad,[n,i]); fi;
      fi;
    od;
  od;
  Print("noncyclic p-groups with nilpotent Aut: ",cnt,", non-p Aut among them: ",bad,"\n");
end;;
RunHelle();
# (b) independent bound checks: all groups K with trivial centre, order <= 127
RunBoundsV := function()
  local n,i,K,ab,A,odd,comp,two,R,Q,S,all;
  odd:=[]; comp:=[]; two:=[]; all:=[];
  for n in [2..127] do
    for i in [1..NrSmallGroups(n)] do
      K:=SmallGroup(n,i);
      if Size(Centre(K))>1 then continue; fi;
      Add(all,[n,i]);
      A:=AutomorphismGroup(K);
      if Size(A)=n then Add(comp,[n,i,Size(K)/Size(DerivedSubgroup(K))]); fi;
      if IsOddInt(Size(K)/Size(DerivedSubgroup(K))) then Add(odd,[n,i]); fi;
      if n<=63 then
        R:=Last(LowerCentralSeries(K)); Q:=K/R;
        S:=SylowSubgroup(Q,2);
        if not IsAbelian(S) then Add(two,[n,i]); fi;
      fi;
    od;
  od;
  Print("centreless (incl. trivial) <=127: ",Length(all),"\n");
  Print("complete <=127 [n,i,|K^ab|]: ",comp,"\n");
  Print("complete with odd abelianization: ",Filtered(comp,x->IsOddInt(x[3]) and x[1]>1),"\n");
  Print("odd abelianization count: ",Length(odd),"\n");
  Print("centreless <=63 with nonabelian Sylow 2 in K/gamma_infty: ",two,"\n");
end;;
RunBoundsV();
# (c) independent twist check, W as a subgroup; |N| <= 64, Aut N a 2-group, Z(N) noncyclic
RunTwistV := function()
  local n,i,X,Z,A,m,Zm,W,cnt,bad,elig;
  cnt:=0; bad:=[]; elig:=0;
  for n in [4,8,16,32,64] do
    for i in [1..NrSmallGroups(n)] do
      X:=SmallGroup(n,i); Z:=Centre(X);
      if IsCyclic(Z) then continue; fi;
      A:=AutomorphismGroup(X);
      if not ForAll(Set(FactorsInt(Size(A))),x->x=2) then continue; fi;
      elig:=elig+1;
      m:=2;
      while m<Exponent(Z) do
        Zm:=Subgroup(Z,Filtered(AsList(Z),z->IsOne(z^m)));
        W:=Subgroup(A,Filtered(AsList(Centre(A)),a->ForAll(GeneratorsOfGroup(Zm),z->Image(a,z)=z)));
        cnt:=cnt+1;
        if Exponent(W)>=Exponent(Z) then Add(bad,[n,i,m]); fi;
        m:=2*m;
      od;
    od;
  od;
  Print("twist: eligible ",elig,", pairs ",cnt,", exp W >= exp Z: ",bad,"\n");
end;;
RunTwistV();
Print("DONE\n");
QUIT;
