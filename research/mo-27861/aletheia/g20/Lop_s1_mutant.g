Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

LopRequireCommutators := false;;

# Each candidate is [quotient element, lift, weight]. One generator of
# each cyclic subgroup suffices for the search for a direct product.
LopBases := function(q,candidates,firstOnly)
  local lines,reps,c,h,b,ans;
  lines:=[]; reps:=[]; ans:=[];
  for c in candidates do
    if not IsOne(c[1]) then
      h:=Subgroup(q,[c[1]]);
      if not h in lines then Add(lines,h); Add(reps,c); fi;
    fi;
  od;
  for b in Combinations(reps,Length(AbelianInvariants(q))) do
    if Product(b,c->Order(c[1]))=Size(q) and
       Size(Subgroup(q,List(b,c->c[1])))=Size(q) then
      Add(ans,b);
      if firstOnly then break; fi;
    fi;
  od;
  return ans;
end;;

LopDirect := function(b,parts)
  return Product(parts,Size)=Size(b) and
    Size(Subgroup(b,Concatenation(List(parts,GeneratorsOfGroup))))=Size(b);
end;;

LopAdmits := function(parts,w,powers,brackets)
  local i,j,m;
  m:=Length(parts);
  if ForAll(w,IsZero) and ForAll(parts{[2..m]},IsTrivial) then return false; fi;
  for i in [1..Length(w)] do
    if not powers[i] in parts[1+w[i]] then return false; fi;
    if LopRequireCommutators then
      for j in [1..i-1] do
        if not brackets[i][j] in parts[1+((w[i]+w[j]) mod m)] then
          return false;
        fi;
      od;
    fi;
  od;
  return true;
end;;

# Evaluate the proposed normal-form map on every element, then ask GAP
# for a checked homomorphism on the *library* generators of the group.
LopCheck := function(g,parts,x,e,w,t,tau)
  local m,table,i,factors,a,b,rows,domain,images,gens,f,why;
  m:=Length(parts);
  why:=Concatenation(" id=",String(IdGroup(g))," weights=",String(w),
                     " component sizes=",String(List(parts,Size)));
  table:=[[One(g),One(g)]];
  for i in [1..Length(x)+m] do
    if i<=Length(x) then
      factors:=List([0..e[i]-1],a->[x[i]^a,x[i]^(a*t[w[i]+1])]);
    else
      b:=i-Length(x);
      factors:=List(Elements(parts[b]),a->[a,a^t[b]]);
    fi;
    rows:=[];
    for a in table do
      for b in factors do Add(rows,[a[1]*b[1],a[2]*b[2]]); od;
    od;
    table:=rows;
  od;
  domain:=List(table,a->a[1]); images:=List(table,a->a[2]);
  SortParallel(domain,images);
  if domain<>AsSSortedList(g) then ScreenFail(Concatenation("normal forms",why)); fi;
  gens:=GeneratorsOfGroup(g);
  f:=GroupHomomorphismByImages(g,g,gens,List(gens,a->images[PositionSorted(domain,a)]));
  if f=fail or not IsBijective(f) or List(domain,a->Image(f,a))<>images then
    ScreenFail(Concatenation("not an automorphism",why));
  fi;
  if IsOne(f) or m mod Order(f)<>0 then ScreenFail(Concatenation("wrong order",why)); fi;
  if tau<>fail and f<>tau then ScreenFail(Concatenation("wrong recovered map",why)); fi;
end;;

LopForward := function(g,d,z,t)
  local m,count,b,proj,q,subs,splits,bases,basis,lifts,x,e,w,
        powers,brackets,bits,weights,parts,central,proper;
  m:=Length(t); count:=0; central:=0; proper:=0;
  for b in Filtered(AllSubgroups(z),h->IsSubgroup(h,d)) do
    proj:=NaturalHomomorphismByNormalSubgroup(g,b);
    q:=Image(proj);
    subs:=AllSubgroups(b);
    splits:=Filtered(Cartesian(List(t,a->subs)),s->LopDirect(b,s));
    bases:=LopBases(q,List(Elements(q),a->[a,PreImagesRepresentative(proj,a),0]),false);
    for basis in bases do
      e:=List(basis,c->Order(c[1]));
      weights:=Cartesian(List(e,a->[0..m-1]));
      lifts:=[List(basis,c->c[2])];
      if Size(g)=27 and not IsAbelian(g) then
        lifts:=Cartesian(List(basis,c->List(Elements(b),a->c[2]*a)));
      fi;
      for x in lifts do
        powers:=List([1..Length(x)],i->x[i]^e[i]);
        brackets:=List(x,a->List(x,c->Comm(a,c)));
        for parts in splits do
          for w in weights do
            if LopAdmits(parts,w,powers,brackets) then
              LopCheck(g,parts,x,e,w,t,fail);
              count:=count+1;
              if b=z then central:=central+1; else proper:=proper+1; fi;
            fi;
          od;
        od;
      od;
    od;
  od;
  return [count,central,proper];
end;;

# Start again from actual automorphisms. Search the whole group for
# eigenlifts; diagonal action only on the quotient would not suffice.
LopRecover := function(g,z,t,tau)
  local parts,proj,q,candidates,i,y,bases,x,e,w,powers,brackets;
  parts:=List(t,s->Filtered(Elements(z),a->Image(tau,a)=a^s));
  if not ForAll(parts,h->Size(Subgroup(z,h))=Length(h)) then
    ScreenFail(Concatenation("central eigenspaces ",String(IdGroup(g))));
  fi;
  parts:=List(parts,h->Subgroup(z,h));
  if not LopDirect(z,parts) then ScreenFail(Concatenation("center ",String(IdGroup(g)))); fi;
  proj:=NaturalHomomorphismByNormalSubgroup(g,z); q:=Image(proj);
  candidates:=[];
  for y in Difference(Elements(g),Elements(z)) do
    for i in [1..Length(t)] do
      if Image(tau,y)=y^t[i] then Add(candidates,[Image(proj,y),y,i-1]); fi;
    od;
  od;
  bases:=LopBases(q,candidates,true);
  if IsEmpty(bases) then ScreenFail(Concatenation("no eigenbasis ",String(IdGroup(g)))); fi;
  x:=List(bases[1],c->c[2]); e:=List(bases[1],c->Order(c[1])); w:=List(bases[1],c->c[3]);
  powers:=List([1..Length(x)],i->x[i]^e[i]);
  brackets:=List(x,a->List(x,c->Comm(a,c)));
  if not LopAdmits(parts,w,powers,brackets) then
    ScreenFail(Concatenation("invalid recovered grading ",String(IdGroup(g))));
  fi;
  LopCheck(g,parts,x,e,w,t,tau);
end;;

LopTest := function(g,p)
  local n,u,t,z,d,autsize,exists,counts,recovered,c,tau,extraspecial;
  n:=Exponent(g); u:=PowerModInt(PrimitiveRootMod(p),n,n);
  if OrderMod(u,p)<>p-1 or PowerModInt(u,p-1,n)<>1 then ScreenFail("root"); fi;
  t:=List([0..p-2],i->PowerModInt(u,i,n));
  z:=Center(g); d:=DerivedSubgroup(g);
  autsize:=Size(AutSucc(g)); exists:=Gcd(autsize,p-1)>1;
  counts:=LopForward(g,d,z,t);
  if (counts[1]>0)<>exists or (counts[2]>0)<>exists then
    ScreenFail(Concatenation("grading versus Aut order ",String(IdGroup(g))));
  fi;
  extraspecial:=Size(z)=p and z=d and z=FrattiniSubgroup(g);
  if (IsAbelian(g) or n=p or extraspecial) and not exists then
    ScreenFail(Concatenation("corollary ",String(IdGroup(g))));
  fi;
  recovered:=0;
  if exists then
    # Conjugating a witness transports its basis and every component.
    for c in ConjugacyClasses(AutomorphismGroup(g)) do
      tau:=Representative(c);
      if Order(tau)>1 and (p-1) mod Order(tau)=0 then
        LopRecover(g,z,t,tau);
        recovered:=recovered+Size(c);
      fi;
    od;
    if recovered=0 then ScreenFail("missing automorphism classes"); fi;
  fi;
  Print(IdGroup(g)," Aut=",autsize," maps [total,Z,proper]=",counts,
        " recovered up to conjugacy (weighted)=",recovered,"\n");
end;;

for LopN in [3,9,27,25,81,125,343] do
  for LopG in AllSmallGroups(LopN) do
    if LopN<81 or NilpotencyClassOfGroup(LopG)=2 then
      LopTest(LopG,FactorsInt(LopN)[1]);
    fi;
  od;
od;
# Negative case: B is forced, and changing a lift cannot affect its
# cube or commutators. The cyclic-line search covers every basis here.
LopTest(SmallGroup(729,135),3);
ScreenPass();
