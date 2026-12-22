SizeScreen([180,40]);;
Print("GAP ",GAPInfo.Version,"\n");
Complete5:=NewDictionary([1,1],true);;
AutP5:=NewDictionary([1,1],true);;
Cached5:=function(cache,G,p)
  local key,ok;
  key:=IdGroup(G);
  if KnowsDictionary(cache,key) then return LookupDictionary(cache,key); fi;
  G:=SmallGroup(key[1],key[2]);
  if p=0 then ok:=IsTrivial(Centre(G)) and Size(AutomorphismGroup(G))=Size(G);
  else ok:=ForAll(Set(FactorsInt(Size(AutomorphismGroup(G)))),x->x=p); fi;
  AddDictionary(cache,key,ok);
  return ok;
end;;
Test5:=function(G)
  local H,D,Q,B,q,p,S,pi,P,T,part;
  H:=First(UpperCentralSeries(G));
  D:=Last(LowerCentralSeries(G));
  if not IsTrivial(Intersection(D,H)) then return 4; fi;
  Q:=G/ClosureGroup(D,H);
  for p in Set(FactorsInt(Size(H))) do
    S:=SylowSubgroup(H,p);
    if Size(Q) mod p=0 then
      if p<>2 or Size(S)<>2 or not IsCyclic(SylowSubgroup(Q,p)) then return 5; fi;
      P:=G/D;
      T:=SylowSubgroup(P,p);
      if not IsAbelian(T) or Exponent(T)<>Size(SylowSubgroup(Q,p)) then return 6; fi;
    elif IsCyclic(S) or not Cached5(AutP5,S,p) then return 7;
    fi;
  od;
  if not Cached5(Complete5,G/H,0) then return 8; fi;
  return 9;
end;;
Run5:=function()
  local n,i,G,r,k,cnt,examples,ids,s,aut;
  cnt:=[0,0,0,0,0,0,0,0,0]; examples:=List(cnt,x->[]); ids:=[];
  for n in [1..511] do
    for i in [1..NrSmallGroups(n)] do
      cnt[1]:=cnt[1]+1;
      if IsPrimePowerInt(n) or n=1 then continue; fi;
      G:=SmallGroup(n,i);
      if IsNilpotentGroup(G) or IsTrivial(Centre(G)) then continue; fi;
      cnt[2]:=cnt[2]+1;
      if not IsCyclic(Centre(G)) then continue; fi;
      cnt[3]:=cnt[3]+1;
      k:=Test5(G);
      cnt[k]:=cnt[k]+1;
      if Length(examples[k])<5 then Add(examples[k],[n,i]); fi;
      if k=9 then
        aut:=IdGroup(AutomorphismGroup(G));
        Add(ids,[n,i,Size(First(UpperCentralSeries(G))),aut]);
      fi;
    od;
    if n mod 64=0 then Print("through ",n," ",cnt,"\n"); fi;
  od;
  Print("all, nonnil with centre, cyclic centre, disjoint fail, overlap fail, split fail, independent fail, complete fail, pass\n");
  Print(cnt,"\n");
  if cnt[1]<>92804 or Sum(cnt{[4..9]})<>cnt[3] then Error("coverage"); fi;
  for k in [4..8] do Print("case ",k,": ",examples[k],"\n"); od;
  Print("passed [n,i,|H|,Id(Aut G)]: ",ids,"\n");
  Print("nonfixed among survivors: ",Filtered(ids,x->x{[1,2]}<>x[4]),"\nDONE\n");
end;;
Run5();
QUIT;
