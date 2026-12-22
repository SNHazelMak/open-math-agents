SizeScreen([4000,24]);;
F4Dir := ".";;
Read("fam4.g");;
Read("cand_F5.g");;
Read("../../evolve/evaluate.g");;

# Compare in stages; expensive order counting is done only if needed.
F5Test := function(P,N)
  local m,stat, ref,fun,j,w;
  fun := [AbelianInvariants, Exponent, G->Size(Centre(G)),
          G->Size(DerivedSubgroup(G)), G->Number(G,x->x^2=One(G)),
          G->Size(FrattiniSubgroup(G))];
  ref := [];;
  stat := List([1..Length(fun)+2],i->0);
  for m in EvKernelsToC4(P) do
    for j in [1..Length(fun)] do
      if not IsBound(ref[j]) then ref[j]:=fun[j](N); fi;
      if fun[j](m)<>ref[j] then break; fi;
    od;
    if j=Length(fun) and fun[j](m)=ref[j] then
      if EvIso(m,N) then j:=Length(fun)+2; else j:=Length(fun)+1; fi;
    fi;
    stat[j] := stat[j]+1;
  od;
  return stat;
end;;

F5Scan := function(ord, ids, kinds, budget, onlyIso)
  local start,st,total,j,n,c,b,D,z,kind,id,p0,stop, abelian;
  start := Runtime();
  total := [0,0,0,0,0,0,0,0];; n:=0;; stop:=false;; abelian:=0;;
  for id in ids do
    if Runtime()-start>=budget then stop:=true; break; fi;
    p0 := SmallGroup(ord,id);
    for c in F4Cases(p0) do
      if onlyIso and IdGroup(c[1])<>IdGroup(c[2]) then continue; fi;
      if Runtime()-start>=budget then stop:=true; break; fi;
      D := Intersection(Intersection(c[1],c[2]),Centre(p0));
      for z in Filtered(D,u->Order(u)=2) do
        for kind in kinds do
          b:=F5Build(p0,c[1],c[2],z,kind);
          if RankPGroup(b[1])>5 or IsAbelian(b[1]) then
            abelian:=abelian+1; continue;
          fi;
          st:=F5Test(b[1],b[2]); n:=n+1; total:=total+st;
          if st[7]+st[8]>0 then
            Print("near-match base=", [ord,id], " kind=", kind, " z pc coordinates=",
              ExponentsOfPcElement(Pcgs(p0),z), " N0 pcgs=",List(Pcgs(c[1]),x->ExponentsOfPcElement(Pcgs(p0),x)),
              " M0 pcgs=",List(Pcgs(c[2]),x->ExponentsOfPcElement(Pcgs(p0),x)), " stat=",st,"\n");
            Print(EvEvaluate(b[1]),"\n");
          fi;
        od;
      od;
    od;
    if stop then break; fi;
  od;
  Print("F5 scan ",ord," through id ",id, " complete=",not stop,
        " tests=",n," skipped=",abelian," reason counts=",total,"\n");
end;;

EvMain();
F5Scan(64,[1..267],["diag"],100000,true);
F5Scan(128,[1..100],["diag","even"],100000,true);
QUIT;
