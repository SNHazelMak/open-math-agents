SizeScreen([180,40]);;
Print("GAP ",GAPInfo.Version,"\n");
Info5 := function(G)
  local D,H,B,Q,P,C,intersection,central,abelian,pi;
  D:=Last(LowerCentralSeries(G));
  H:=First(UpperCentralSeries(G));
  if not IsTrivial(Centre(G)) and IsTrivial(H) then Error("upper series order"); fi;
  B:=ClosureGroup(D,H);
  intersection:=Size(Intersection(D,H));
  Q:=G/B;
  pi:=NaturalHomomorphismByNormalSubgroup(G,D);
  P:=Range(pi);
  C:=Centre(P);
  central:=Index(P,ClosureGroup(C,Image(pi,H)));
  abelian:=IsAbelian(Q);
  return rec(index:=Index(G,H), d:=Size(D), h:=Size(H), q:=Size(Q),
    disjoint:=intersection=1, abelian:=abelian, lift:=central=Index(Q,Centre(Q)));
end;;
Run5:=function()
  local n,i,G,r,k,counts,examples,last,nonabel;
  counts:=[0,0,0,0,0,0,0,0,0,0]; examples:=List(counts,x->[]); nonabel:=[];
  for n in [1..511] do
    for i in [1..NrSmallGroups(n)] do
      counts[1]:=counts[1]+1;
      if IsPrimePowerInt(n) or n=1 then continue; fi;
      G:=SmallGroup(n,i);
      if IsNilpotentGroup(G) then continue; fi;
      counts[2]:=counts[2]+1;
      if IsTrivial(Centre(G)) then continue; fi;
      counts[3]:=counts[3]+1;
      r:=Info5(G);
      if not r.disjoint then k:=4;
      elif not r.lift then
        if r.abelian then k:=5; else k:=6; fi;
      elif r.abelian then
        if Gcd(r.h,r.q)=1 then k:=7; else k:=8; fi;
      else
        if Gcd(r.h,r.q)=1 then k:=9; else k:=10; fi;
      fi;
      counts[k]:=counts[k]+1;
      if Length(examples[k])<5 then Add(examples[k],[n,i]); fi;
      if k=10 then Add(nonabel,[n,i,r.q,r.h]); fi;
    od;
    if n mod 64=0 then Print("through ",n," ",counts,"\n"); fi;
  od;
  Print("all, nonnilpotent, with centre, D-intersection fail, ab/nonab lift fail, ab then nonab lift pass (coprime/not):\n");
  Print(counts,"\n");
  if counts[1]<>92804 or Sum(counts{[4..10]})<>counts[3] then Error("coverage"); fi;
  for k in [4..10] do Print("case ",k,": ",examples[k],"\n"); od;
  Print("nonabelian noncoprime passing first cases [n,i,|Q|,|H|]: ",nonabel{[1..Minimum(20,Length(nonabel))]},"\nDONE\n");
end;;
Run5();
QUIT;
