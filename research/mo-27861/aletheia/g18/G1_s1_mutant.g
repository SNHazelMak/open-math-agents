Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

G1HomSize := function(u, z)
  local factors;
  factors := AbelianInvariants(z);
  return Product(AbelianInvariants(u), r -> Product(factors, s -> Gcd(r,s)));
end;;

# Compute the kernel size from the permutation action on P/Z, not from Hom.
G1CentralSize := function(p, z, aut)
  local q, points, lifts, action;
  q := NaturalHomomorphismByNormalSubgroup(p,z);
  points := AsSSortedList(Image(q));
  lifts := List(points, x -> PreImagesRepresentative(q,x));
  action := List(GeneratorsOfGroup(aut), a -> PermList(List(lifts,
    x -> PositionSorted(points,Image(q,Image(a,x))))));
  return Size(aut)/Size(Group(action));
end;;

G1Check := function(p, counts)
  local id,z,b,phi,u,v,e,d,k,h,l,aut,o,gens,images,t,f,twist,n,sharp;
  id := IdGroup(p);
  z := Center(p);
  b := DerivedSubgroup(p);
  phi := FrattiniSubgroup(p);
  u := p/b;
  v := p/ClosureGroup(b,z);
  e := Exponent(z);
  d := Length(MinimalGeneratingSet(p));
  k := Size(Center(p/z));
  h := G1HomSize(u,z);
  l := G1HomSize(v,Intersection(z,b));
  aut := AutomorphismGroup(p);
  o := Index(aut,InnerAutomorphismsAutomorphismGroup(aut));
  counts.total := counts.total+1;
  if k > l then ScreenFail(Concatenation("B ",String([id,k,l]))); fi;
  if k = l then counts.tightB := counts.tightB+1; fi;
  if IsSubgroup(phi,z) then
    counts.a := counts.a+1;
    if G1CentralSize(p,z,aut) <> h or o*k < h then
      ScreenFail(Concatenation("A central ",String([id,o,k,h])));
    fi;
    # Every map P -> Z factors through U. Enumerate by generator images
    # in the small cases and check the actual twisted maps.
    if Size(p) <= 32 and Size(z)^d <= 256 then
      gens := MinimalGeneratingSet(p);
      n := 0;
      for images in Tuples(AsList(z),d) do
        f := GroupHomomorphismByImages(p,z,gens,images);
        if f <> fail then
          n := n+1;
          twist := GroupHomomorphismByImages(p,p,gens,List(gens,x -> x*Image(f,x)));
          if twist = fail or not IsBijective(twist) then
            ScreenFail(Concatenation("A twist ",String(id)));
          fi;
        fi;
      od;
      if n <> h then ScreenFail(Concatenation("Hom count ",String(id))); fi;
      counts.twists := counts.twists+n;
    fi;
    if Exponent(u) >= e then
      sharp := Size(z)*2^(d-1)+1;
      if o*k < sharp then
        ScreenFail(Concatenation("A exponent bound [id,lhs,rhs] ",String([id,o*k,sharp])));
      fi;
      if o*k = sharp then counts.tightA := counts.tightA+1; fi;
    fi;
  elif e >= 4 then
    counts.c := counts.c+1;
    if o < 4 then ScreenFail(Concatenation("C ",String([id,o]))); fi;
  fi;
  if o = 2 then
    if e >= 4 then
      t := ClosureGroup(b,Subgroup(p,List(GeneratorsOfGroup(p),x -> x^e)));
      if not ForAll(GeneratorsOfGroup(aut),a -> ForAll(GeneratorsOfGroup(z),x -> Image(a,x)=x))
         or not IsSubgroup(phi,z) or h <> G1HomSize(v,z) or not IsSubgroup(t,z)
         or h > 2*k or (Exponent(u) >= e and
           (k < Size(z)*2^(d-2) or Size(z)*2^(d-1) > Size(aut))) then
        ScreenFail(Concatenation("D ",String(id)));
      fi;
    fi;
    if e <> 2 or not id in [[8,3],[16,8]] then
      ScreenFail(Concatenation("unexpected Out order 2 ",String([id,e])));
    fi;
    AddSet(counts.two,id);
  fi;
end;;

G1Run := function()
  local counts,n,i,p,id;
  counts := rec(total:=0,a:=0,c:=0,twists:=0,tightA:=0,tightB:=0,two:=[]);
  if Sum([3..8],r -> NumberSmallGroups(2^r)-NrPartitions(r)) <> 58694 then
    ScreenFail("nonabelian catalogue count");
  fi;
  for n in [8,16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      p := SmallGroup(n,i);
      if not IsAbelian(p) then G1Check(p,counts); fi;
    od;
  od;
  for id in [[128,742],[128,749],[128,763],[256,3000],[256,3001],[256,3002]] do
    p := SmallGroup(id[1],id[2]);
    if not IsAbelian(p) then G1Check(p,counts); fi;
  od;
  Print(counts,"\n");
  if counts.two <> [[8,3],[16,8]] or Minimum(counts.tightA,counts.tightB,
      counts.c,counts.twists) = 0 then ScreenFail("missing control cases"); fi;
end;;
G1Run();
ScreenPass();
