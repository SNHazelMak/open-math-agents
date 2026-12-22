Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Test the actual automorphism action, not just the orders of the groups.
# D8 and 16.8 have outer order two. The C4-centred examples have larger
# outer groups: test the product Inn*T there, not the full-A conclusion.
# None of these local controls is assumed to be a periodic orbit.
CheckAction := function(id)
  local p,z,a,inn,c,pi,w,gs,twists,t,b,x,fix;
  p := SmallGroup(id[1],id[2]);
  z := Center(p);
  a := AutomorphismGroup(p);
  inn := InnerAutomorphismsAutomorphismGroup(a);
  c := Center(inn);
  pi := NaturalHomomorphismByNormalSubgroup(p,ClosureGroup(z,DerivedSubgroup(p)));
  w := Image(pi);
  gs := GeneratorsOfGroup(p);
  twists := List(AllHomomorphisms(w,z), f -> GroupHomomorphismByImages(p,p,gs,
                 List(gs,g -> g*Image(f,Image(pi,g)))));
  t := Centralizer(a,inn);
  fix := f -> ForAll(GeneratorsOfGroup(z),g -> Image(f,g)=g);
  if Index(a,inn)=2 and not ForAll(GeneratorsOfGroup(a),fix) then
    ScreenFail(Concatenation("centre moved: ",String(id)));
  fi;
  if not ForAll(GeneratorsOfGroup(t),fix) or Set(twists)<>Set(Elements(t))
     or Size(t)<>Length(twists) or Exponent(w)<Exponent(z) then
    ScreenFail(Concatenation("central twists or N1: ",String(id)));
  fi;
  if Size(t)=Size(c) then
    if t<>c then ScreenFail("N2b: central twists differ from Z(Inn)"); fi;
  elif Size(t)=2*Size(c) then
    b := ClosureGroup(inn,t);
    if Intersection(inn,t)<>c or Center(b)<>t or (Index(a,inn)=2 and b<>a) then
      ScreenFail("N2a: central product");
    fi;
    x := Intersection(c,FrattiniSubgroup(inn));
    if Exponent(Intersection(Center(b),FrattiniSubgroup(b)))>=Exponent(z)
       and Exponent(x)<Exponent(z) then ScreenFail("N2a: Frattini exponent"); fi;
  else
    ScreenFail("unexpected twist index on control");
  fi;
  Print(id," outer=",Index(a,inn)," |Z(Inn)|=",Size(c)," |T|=",Size(t),"\n");
end;;

# For finite I, the torsion in the kernel of GAP's polycyclic Schur
# extension is M(I). A multiplier map loses a central involution if it
# kills every commutator of its lift with lifts of a generating set.
# Any nontrivial extra central subgroup contains such an involution.
CountMaps := function(g,z,cost,detail)
  local q,epi,m,toPC,maps,gens,rows,x,y,r,raw;
  q := Image(IsomorphismPcpGroup(g));
  epi := SchurExtensionEpimorphism(q);
  m := TorsionSubgroup(Kernel(epi));
  toPC := IsomorphismPcGroup(m);
  if Exponent(Image(toPC))<Exponent(Center(g)) then return "multiplier"; fi;
  # Do not enumerate millions of maps for the elementary abelian tail.
  raw := Product(AbelianInvariants(Image(toPC)),
                 d -> Number(Elements(z),e -> IsOne(e^d)));
  if cost>512*raw then return "raw"; fi;
  maps := AllHomomorphisms(Image(toPC),z);
  if Length(maps)<>raw then ScreenFail("multiplier map count mismatch"); fi;
  gens := List(GeneratorsOfGroup(q),s -> PreImagesRepresentative(epi,s));
  rows := [];
  for x in Filtered(Elements(Center(q)),s -> Order(s)=2) do
    y := PreImagesRepresentative(epi,x);
    Add(rows,Set(gens,s -> Image(toPC,Comm(y,s))));
  od;
  r := Number(maps,f -> ForAll(rows,row -> ForAny(row,s -> not IsOne(Image(f,s)))));
  if detail then
    Print(IdGroup(g)," Z=",AbelianInvariants(z)," |Hom(M,Z)|=",raw,
          " R=",r," cost/512=",cost/512,"\n");
  fi;
  return r;
end;;

# Sample a superset: only use tests specified numerically in P6. In
# particular do not assume a definition of the unquoted P4 condition F1.
CheckPair := function(n,i,z,role)
  local g,w,c,homtype,h,u,cost,r,passes;
  g := SmallGroup(n,i);
  c := Center(g);
  w := AbelianInvariants(g);
  homtype := Filtered(Concatenation(List(w,d ->
               List(AbelianInvariants(z),e -> Gcd(d,e)))),d -> d>1);
  h := Product(homtype);
  u := Size(c);
  if not ForAll(AbelianInvariants(c),d ->
       Number(AbelianInvariants(c),e -> e>=d)<=Number(homtype,e -> e>=d))
     or h>512/n*u then return "embedding/index"; fi;
  if n=256 then
    if Maximum(w)<Exponent(z) then return "N1"; fi;
    if h=u and SortedList(homtype)<>SortedList(AbelianInvariants(c)) then
      return "N2b";
    elif h=2*u and Exponent(Intersection(c,FrattiniSubgroup(g)))<Exponent(z) then
      return "N2a";
    fi;
  fi;
  cost := Size(AutomorphismGroup(g))*Size(AutomorphismGroup(z));
  r := CountMaps(g,z,cost,role<>"sample");
  if not IsInt(r) then return r; fi;
  passes := cost<=512*r;
  if role="survivor" then
    if not passes then
      ScreenFail(Concatenation("Schur inequality rejects listed survivor ",String([n,i])));
    fi;
    return "survivor";
  fi;
  if role="exception" and r<>0 then ScreenFail("nonzero R for named exception"); fi;
  if passes then
    ScreenFail(Concatenation("sample survives tested conditions: ",String([n,i])));
  fi;
  return "refined";
end;;

RunScreen := function()
  local id,z,exceptions,around,ids,n,i,res,results,role;
  for id in [[8,3],[16,8],[64,28],[64,30],[128,68]] do CheckAction(id); od;
  z := CyclicGroup(4);
  exceptions := [1984,2198,3922,14369,14843];
  around := Concatenation(List(exceptions,i -> [i-5..i+5]));
  for n in [128,256] do
    if n=128 then ids := Concatenation([1091..1105],[2320..2328]);
    else ids := Concatenation([333..346],around,[27525,27526,27528,27529,27536],
                              [28040..28046]); fi;
    results := [];
    for i in ids do
      role := "sample";
      if n=256 and i in exceptions then role := "exception"; fi;
      res := CheckPair(n,i,z,role);
      if role="exception" and res<>"refined" then
        ScreenFail(Concatenation("named pair rejected before R: ",String(i)," ",res));
      fi;
      Add(results,res);
    od;
    Print(n," C4 sample: ",Collected(results),"\n");
    if not "raw" in results then ScreenFail("no raw Schur rejection"); fi;
    if n=256 and not ("N1" in results and "N2a" in results) then
      ScreenFail("missing N1 or N2a rejection");
    fi;
  od;
  for id in [[2,AbelianGroup([4,2])],[65,z],[75,z]] do
    if CheckPair(128,id[1],id[2],"survivor")<>"survivor" then
      ScreenFail("listed 128 survivor failed preliminary conditions");
    fi;
  od;
end;;
RunScreen();
ScreenPass();
