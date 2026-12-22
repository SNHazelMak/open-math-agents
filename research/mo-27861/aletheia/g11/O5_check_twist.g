SizeScreen([190,40]);;
Print("GAP ",GAPInfo.Version,"\n");
RunTwist5:=function()
  local n,i,X,Z,A,m,V,W,e,good,total,all,count,same;
  good:=[]; total:=0; count:=0; all:=0; same:=[];
  for n in [2,4,8,16,32,64] do
    for i in [1..NrSmallGroups(n)] do
      X:=SmallGroup(n,i);
      all:=all+1;
      Z:=Centre(X);
      if IsCyclic(Z) or Exponent(Z)<=2 then continue; fi;
      A:=AutomorphismGroup(X);
      if not IsPGroup(A) or Size(A) mod 2<>0 then continue; fi;
      total:=total+1;
      for m in [2,4,8,16,32] do
        if m>=Exponent(Z) then continue; fi;
        count:=count+1;
        V:=Filtered(AsList(Z),z->IsOne(z^m));
        W:=Filtered(AsList(Centre(A)),a->ForAll(V,z->Image(a,z)=z));
        e:=Maximum(List(W,Order));
        if e>m then Add(good,[n,i,m,AbelianInvariants(Z),Size(A),e]); fi;
        if e>=Exponent(Z) then Add(same,[n,i,m,Exponent(Z),e]); fi;
      od;
    od;
  od;
  Print("2-groups, eligible, pairs: ",[all,total,count],"\n");
  Print("exponent W above m (n,i,m,Z,|Aut|,exponent W): ",good,"\n");
  Print("exponent W at least exponent Z (n,i,m,exp Z,exp W): ",same,"\nDONE\n");
end;;
RunTwist5();
QUIT;
