SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cand_split_64_138.g");;
Read("../../evolve/evaluate.g");;
CheckLines := function(n,ids)
  local i,p,a,ms,mi,t,u,k,ki,gs,m,typ,j,hs,stats,cache,out;
  stats := [0,0,0,0,0,0,0,0];
  for i in ids do
    if Runtime()>190000 then break; fi;
    stats[1] := stats[1]+1;
    p := SmallGroup(n,i);
    a := AbelianInvariants(p);
    if Length(a)<3 or Maximum(a)<4 then continue; fi;
    ms := EvKernelsToC4(p);
    mi := List(ms,IdGroup);
    t := EvTriples(p);
    cache := List(ms,x->[]);
    for u in t[2] do
      k := u[1]; ki := IdGroup(k);
      gs := t[1]{u[2]};
      out := Number(gs,g->not IsSubset(k,Centre(g)));
      if out>0 and Length(Set(List(gs,g->Size(Centre(g)))))=1 then
        if out<>3 or Size(ClosureGroup(k,Centralizer(p,k)))<>n then Error("centralizer"); fi;
        stats[2] := stats[2]+1;
      fi;
      for j in Positions(mi,ki) do
        m := ms[j];
        if ForAny(gs,g->IsSubset(g,m)) then continue; fi;
        stats[3] := stats[3]+1;
        if out=3 then
          stats[8] := stats[8]+1;
          if stats[8]=1 then Print("Equal centers, kernel iso: ",[n,i],", kernels=",ki,", G=",List(gs,IdGroup),"\n"); fi;
          if Length(Set(List(gs,IdGroup)))=1 then Error("center test"); fi;
        fi;
        for typ in u[2] do
          if not IsBound(cache[j][typ]) then cache[j][typ] := IdGroup(Intersection(m,t[1][typ])); fi;
        od;
        hs := cache[j]{u[2]};
        stats[3+Length(Set(hs))] := stats[3+Length(Set(hs))]+1;
        if Size(Set(List(gs,IdGroup)))=1 then stats[7] := stats[7]+1; fi;
      od;
    od;
  od;
  Print(n,": [IDs, centralizer surjective N, Case 2 iso, H types 1/2/3, G types 1, centralizer surjective iso] ",stats,"\n");
end;;
for n in [16,32,64] do CheckLines(n,[1..NrSmallGroups(n)]); od;
CheckLines(128,[696,1082,1613,1614,1615,127,323,514,2157]); 
CheckLines(256,[14226,4689,13875,3700,5,1000,2000,3000,4000,5000]);
QUIT;
