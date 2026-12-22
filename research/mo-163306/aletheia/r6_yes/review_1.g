SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Independent sieve: GQuotients, exact-order bins and conjugacy-class representatives.
ReviewOrders := function(G,e)
  local v,x,t;
  v := List([0..e],i->0);
  for x in G do
    t := Log(Order(x),2)+1;
    v[t] := v[t]+1;
  od;
  return v mod 3;
end;;
ReviewPairs := function(G,e)
  local v,cl,x,t;
  v := List([0..e],i->List([0..e],j->0));
  for cl in ConjugacyClasses(G) do
    x := Representative(cl);
    t := Log(Order(x),2)+1;
    v[t] := v[t]+Size(cl)*ReviewOrders(Centralizer(G,x),e);
  od;
  return List(v,r->r mod 3);
end;;
ReviewSieve := function(n,ids)
  local c4,i,g,qs,q,k,e,t,p,h,hist,pass,aut,idsdone;
  c4 := CyclicGroup(4);
  hist := [0,0,0,0];
  pass := [];
  idsdone := 0;
  for i in ids do
    if Runtime()>300000 then break; fi;
    idsdone := idsdone+1;
    g := SmallGroup(n,i);
    if Maximum(AbelianInvariants(g))<4 then continue; fi;
    qs := GQuotients(g,c4);
    e := Log(Exponent(g),2);
    t := ReviewOrders(g,e);
    p := fail; aut := fail;
    for q in qs do
      k := Kernel(q);
      hist[1] := hist[1]+1;
      if ReviewOrders(k,e)<>t then continue; fi;
      hist[2] := hist[2]+1;
      if IsAbelian(k) then Error("abelian power survivor"); fi;
      if p=fail then p := ReviewPairs(g,e); fi;
      if ReviewPairs(k,e)<>p then continue; fi;
      hist[3] := hist[3]+1;
      if aut=fail then aut := Size(AutomorphismGroup(g)); fi;
      Add(pass,[i,IdGroup(k)[2],aut]);
      if aut mod 3=0 then hist[4] := hist[4]+1; fi;
    od;
  od;
  Print("n=",n," ids processed=",idsdone," [pairs,power,commuting,aut]=",hist,
        " collected [C id,K id,|Aut(C)|]=",Collected(pass),"\n");
end;;

# The cube-free part of a cycling automorphism can change the fixed groups.
ReviewMixed := function()
  local d,z,v,p,m,n,b,a,s,gens,img,fix;
  d := QuaternionGroup(8); z := CyclicGroup(4); v := ElementaryAbelianGroup(4);
  p := DirectProduct(d,z,v);
  m := ClosureGroup(Image(Embedding(p,1)),Image(Embedding(p,3)));
  n := ClosureGroup(Image(Embedding(p,1)),Image(Embedding(p,2)));
  b := List(MinimalGeneratingSet(v),x->Image(Embedding(p,3),x));
  d := Image(Embedding(p,1));
  gens := Concatenation(GeneratorsOfGroup(d),GeneratorsOfGroup(Image(Embedding(p,2))),b);
  img := Concatenation(List(GeneratorsOfGroup(d),x->x^gens[1]),
                    List(GeneratorsOfGroup(Image(Embedding(p,2))),Inverse),[b[2],b[1]*b[2]]);
  a := GroupHomomorphismByImages(p,p,gens,img);
  if not IsBijective(a) or Order(a)<>6 or Image(a,m)<>m or Image(a,n)<>n then Error("bad example"); fi;
  fix := function(g,u) return Subgroup(g,Filtered(g,x->Image(u,x)=x)); end;
  for s in [a,a^2] do
    Print("|P|=",Size(p)," |action|=",Order(s)," C_D=",IdGroup(fix(d,s)),
          " C_N=",IdGroup(fix(n,s))," fixed quotient order=",Index(fix(n,s),fix(d,s)),"\n");
  od;
end;;
if IsBound(ReviewStart) then
  Print("Resuming at ID ",ReviewStart,"\n");
  ReviewSieve(128,[ReviewStart..NrSmallGroups(128)]);
else
  ReviewMixed();
  for n in [16,32,64] do ReviewSieve(n,[1..NrSmallGroups(n)]); od;
  ReviewSieve(256,Concatenation([1..48],List([1..32],i->i*1741)));
  ReviewSieve(128,[1..NrSmallGroups(128)]);
fi;
QUIT;
