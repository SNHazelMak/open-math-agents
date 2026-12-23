Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

LopRequirePowers := false;;

# Enumerate ordered internal direct products, including empty weight spaces.
LopGradings := function(a,m)
  local subs,out,parts,bases,gens;
  subs := AllSubgroups(a);
  out := [];
  for parts in Cartesian(List([1..m],i->subs)) do
    if Product(parts,Size) <> Size(a) then continue; fi;
    bases := List(parts,IndependentGeneratorsOfAbelianGroup);
    gens := Concatenation(bases);
    if Size(Subgroup(a,gens)) = Size(a) then
      Add(out,rec(parts:=parts, gens:=gens,
          weights:=Concatenation(List([1..m],i->List(bases[i],x->i-1)))));
    fi;
  od;
  return out;
end;;

LopCheck := function(g,p,b,label)
  local m,n,root,scalar,proj,q,aut,expected,cl,count,inv,bg,qg,bs,qs,
        xs,ts,idx,i,j,w,rels,bimgs,bmap,opts,ys,gens,imgs,t,tag;
  tag := Concatenation(String(IdGroup(g))," ",label);
  if NilpotencyClassOfGroup(g)>2 or not IsSubgroup(Center(g),b)
     or not IsSubgroup(b,DerivedSubgroup(g)) then ScreenFail(tag); fi;
  m := p-1;
  n := Maximum(p,Exponent(g));
  root := PowerModInt(PrimitiveRootMod(n),n/p,n);
  scalar := List([0..m-1],v->PowerModInt(root,v,n));
  proj := NaturalHomomorphismByNormalSubgroup(g,b);
  q := Image(proj);

  # Both tested choices of B (center and derived subgroup) are characteristic.
  # Count actual nonidentity m-torsion elements independently, by class size.
  aut := AutSucc(g);
  expected := 0;
  if Gcd(Size(aut),m)>1 then
    for cl in ConjugacyClasses(aut) do
      t := Order(Representative(cl));
      if t>1 and m mod t=0 then expected := expected+Size(cl); fi;
    od;
  fi;
  count := 0;
  inv := false;
  bs := LopGradings(b,m);
  qs := LopGradings(q,m);
  for qg in qs do
    xs := List(qg.gens,x->PreImagesRepresentative(proj,x));
    ts := List(qg.gens,Order);
    idx := [1..Length(xs)];
    rels := [];
    for i in idx do
      for j in [1..i-1] do
        Add(rels,[Comm(xs[i],xs[j]),(qg.weights[i]+qg.weights[j]) mod m]);
      od;
    od;
    for bg in bs do
      if Size(bg.parts[1])=Size(b) and Size(qg.parts[1])=Size(q) then continue; fi;
      if not ForAll(rels,r->r[1] in bg.parts[1+r[2]]) then continue; fi;
      bimgs := List([1..Length(bg.gens)],i->bg.gens[i]^scalar[1+bg.weights[i]]);
      bmap := GroupHomomorphismByImages(b,b,bg.gens,bimgs);
      if bmap=fail then ScreenFail(Concatenation("central action ",tag)); fi;
      opts := [];
      for i in idx do
        w := 1+qg.weights[i];
        ys := Filtered(Elements(b),y->not LopRequirePowers or
                                      (xs[i]*y)^ts[i] in bg.parts[w]);
        if IsEmpty(ys) then break; fi;
        # Different eigenlifts x*y can give the same image of the fixed x.
        Add(opts,Set(ys,y->(xs[i]*y)^scalar[w]*Image(bmap,y)^-1));
      od;
      if Length(opts)<>Length(xs) then continue; fi;
      if expected=0 then ScreenFail(Concatenation("grading without torsion ",tag)); fi;
      # The action determines both eigenspace decompositions uniquely. Within
      # each pair the choices on the fixed quotient lifts are independent.
      count := count+Product(List(opts,Length));
      gens := Concatenation(bg.gens,xs);
      imgs := Concatenation(bimgs,List(opts,o->o[1]));
      t := GroupHomomorphismByImages(g,g,gens,imgs);
      if t=fail or not IsBijective(t) or imgs=gens
         or not ForAll(gens,x->Image(t^m,x)=x) then
        ScreenFail(Concatenation("invalid graded power map ",tag));
      fi;
      if Size(q)>1 and Size(bg.parts[1])=Size(b) and Size(qg.parts[1+m/2])=Size(q) then
        inv := true;
        if not ForAll(xs,x->Image(proj,Image(t,x))=Image(proj,x)^-1)
           or not ForAll(bg.gens,x->Image(t,x)=x) then
          ScreenFail(Concatenation("inversion ",tag));
        fi;
      fi;
    od;
  od;
  Print(tag," |Aut|=",Size(aut)," torsion=",expected," graded=",count," inversion=",inv,"\n");
  if count<>expected then ScreenFail(Concatenation("torsion count ",tag)); fi;
  return inv;
end;;

# The first group has no involution; its quotient and center both have rank
# three. The second has a non-elementary central quotient. Test all class-two
# types through 81 and both nonabelian types of order 125, not just split ones.
LopRun := function()
  local g,n,p,b,d,inversions,obstructions,groups;
  inversions := 0;
  obstructions := 0;
  g := SmallGroup(729,135);
  LopCheck(g,3,Center(g),"Z");
  for n in [729,1,3,9,27,81,25,125,625] do
    if n=1 then p:=3; else p:=FactorsInt(n)[1]; fi;
    if n=729 then groups:=[SmallGroup(n,60)];
    elif n=625 then groups:=[SmallGroup(n,6)];
    else groups:=AllSmallGroups(n); fi;
    for g in groups do
      if n in [27,81,125] and NilpotencyClassOfGroup(g)<>2 then continue; fi;
      b := Center(g);
      d := DerivedSubgroup(g);
      if LopCheck(g,p,b,"Z") then
        inversions := inversions+1;
      elif Size(b)<Size(g) then
        obstructions := obstructions+1;
      fi;
      if d<>b then LopCheck(g,p,d,"derived"); fi;
    od;
  od;
  if inversions=0 or obstructions=0 then ScreenFail("missing lift controls"); fi;
end;;

LopRun();;
ScreenPass();
