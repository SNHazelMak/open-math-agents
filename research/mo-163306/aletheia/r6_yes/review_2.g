SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("../../evolve/evaluate.g");;
Read("cand_split_64_138.g");;
EvMain();

CheckMoved := function(r)
  local p,z,v,w,n,m,d,gens,imgs,a,orbit,x;
  p := DirectProduct(CyclicGroup(4),ElementaryAbelianGroup(4),ElementaryAbelianGroup(2^r));
  z := First(Image(Embedding(p,1)),x->Order(x)=4);
  v := MinimalGeneratingSet(Image(Embedding(p,2)));
  w := MinimalGeneratingSet(Image(Embedding(p,3)));
  n := Subgroup(p,Concatenation([z],w));
  m := Subgroup(p,Concatenation(v,[w[1]*z^2],w{[2..r]}));
  d := Intersection(m,n);
  gens := Concatenation([z],v,w);
  imgs := [z,v[2],v[1]*v[2]];
  if r=2 then Append(imgs,[w[2],w[1]*w[2]]);
  else Append(imgs,[w[1],w[1]*w[2],w[2]*w[3]]); fi;
  a := GroupHomomorphismByImages(p,p,gens,imgs);
  if not IsBijective(a) or Image(a,n)<>n or Image(a,d)=d or Index(p,d)<>16
     or not IsCyclic(p/m) or not IsElementaryAbelian(p/n) then Error("bad orbit test"); fi;
  orbit := function(h)
    local k,l;
    k := Image(a,h); l := 1;
    while k<>h do k := Image(a,k); l := l+1; od;
    return l;
  end;
  Print("P=",Size(p)," |tau|=",Order(a)," orbits M,D,G1=",List([m,d,ClosureGroup(n,v[1])],orbit),
    " M~N? ",IdGroup(m)=IdGroup(n),"\n");
end;;
CheckMoved(2); CheckMoved(3);

CheckCentral := function(n,ids)
  local i,g,d,z,q,j,prod,h,p,k,x,c,f,m,r,stats;
  stats := [0,0,0,0,0];
  q := QuaternionGroup(8);
  j := First(Centre(q),v->Order(v)=2);
  for i in ids do
    g := SmallGroup(n,i);
    if Maximum(AbelianInvariants(g))<4 then continue; fi;
    prod := DirectProduct(g,q);
    for z in Filtered(Centre(g),v->Order(v)=2) do
      h := NaturalHomomorphismByNormalSubgroup(prod,Subgroup(prod,
             [Image(Embedding(prod,1),z)*Image(Embedding(prod,2),j)]));
      p := Image(h); k := Image(h,Image(Embedding(prod,1)));
      x := Image(h,Image(Embedding(prod,2)));
      stats[1] := stats[1]+1;
      if Size(ClosureGroup(x,k))<>4*n or not IsTrivial(CommutatorSubgroup(x,k)) then Error("central product"); fi;
      r := g->ClosureGroup(CommutatorSubgroup(DerivedSubgroup(g),g),Agemo(DerivedSubgroup(g),2));
      if r(p)<>r(k) then Error("descent kernel"); fi;
      if Size(r(k))>1 then stats[2] := stats[2]+1; fi;
      for c in MinimalGeneratingSet(x) do
        if r(ClosureGroup(k,c))<>r(k) then Error("line descent"); fi;
      od;
      for f in GQuotients(k,CyclicGroup(4)) do
        d := Kernel(f);
        if not Image(h,Image(Embedding(prod,1),z)) in d then continue; fi;
        m := ClosureGroup(d,x);
        if Size(m)<>n or not IsCyclic(p/m) or Index(p,Intersection(m,k))<>16 then Error("marking"); fi;
        stats[3] := stats[3]+1;
        if Size(DerivedSubgroup(m))=Size(DerivedSubgroup(k)) then stats[4] := stats[4]+1; fi;
        if IdGroup(m)=IdGroup(k) then stats[5] := stats[5]+1; fi;
      od;
    od;
  od;
  Print("central product |P|=",4*n," [products, nontrivial R, markings, derived size matches, iso]=",stats,"\n");
end;;
for n in [4,8,16,32] do CheckCentral(n,[1..NrSmallGroups(n)]); od;
CheckCentral(64,[1,2,3,4,5,6,7,8,19,56,67,91,111,138,199]); 
QUIT;
