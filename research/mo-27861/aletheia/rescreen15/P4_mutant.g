Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

P4RequireReturn := false;;
P4Pairs := [
  [16,3,[4,8]], [16,3,[2,16]], [16,3,[32]],
  [32,2,[2,8]], [32,6,[16]], [32,9,[2,8]], [32,9,[16]], [32,24,[16]],
  [128,2,[2,4]], [128,65,[4]], [128,75,[4]]
];;
Append(P4Pairs,List([8,18,32,34,35,67,90,91,99,123],i->[64,i,[8]]));;

# Kill part of the cover's centre, then glue its remaining centre into c.
# This realizes the pair, not necessarily a periodic group or an Aut hit.
P4Realize := function(q,c)
  local h,subs,k,v,z,t,j,d,graph;
  h := Image(IsomorphismPcGroup(SchurCover(q)));
  subs := AllSubgroups(c);
  for k in AllSubgroups(Center(h)) do
    if Index(Center(h),k)>Size(c) then continue; fi;
    v := h/k;
    z := Center(v);
    if Index(v,z)<>Size(q) then continue; fi;
    t := First(subs,u->AbelianInvariants(u)=AbelianInvariants(z));
    if t=fail then continue; fi;
    j := IsomorphismGroups(z,t);
    d := DirectProduct(v,c);
    graph := List(GeneratorsOfGroup(z),x->Image(Embedding(d,1),x)
                  *Image(Embedding(d,2),Image(j,x))^-1);
    return d/Subgroup(d,graph);
  od;
  return fail;
end;;

P4CheckPair := function(row)
  local q,c,hom,inn,outer,p;
  q := SmallGroup(row[1],row[2]);
  c := AbelianGroup(row[3]);
  if IsAbelian(q) or Size(Epicentre(q)) <> 1 or Exponent(c) < 4
     or Size(q)*Size(c) < 512 or (Size(q)<=64 and Size(q)*Size(c)<>512) then
    ScreenFail(Concatenation("incompatible central quotient ",String(row)));
  fi;
  # Twists by Hom(P/Z,Z) fix Z pointwise. Their intersection with Inn(P)
  # is the centre of Inn(P), so their image in Out(P) must fit there.
  hom := Product(AbelianInvariants(q),
                 n -> Number(Elements(c),x -> x^n=One(c)));
  inn := Size(Center(q));
  outer := 512/Size(q);
  if hom mod inn <> 0 or outer mod (hom/inn) <> 0 then
    ScreenFail(Concatenation("central twists exceed Out budget ",String(row)));
  fi;
  p := P4Realize(q,c);
  if p=fail or IdGroup(p/Center(p))<>row{[1,2]} or
     AbelianInvariants(Center(p))<>row[3] or NilpotencyClassOfGroup(p)<3 then
    ScreenFail(Concatenation("cannot realize central pair ",String(row)));
  fi;
  return p;
end;;
P4Examples := List(P4Pairs,P4CheckPair);;
Print("Realized listed pairs: ",Length(Set(P4Pairs)),"\n");

P4Scan := function()
  local ids,i,p,z,q,k,a,s,inner,out,desc,seen,hits,returns,checks,b;
  # Negative labels denote the independently constructed examples; the
  # positive range includes the whole rank-two SmallGroups block.
  ids := Concatenation([-Length(P4Examples)..-1],[2014],Difference([2..2044],[2014]),
                       [2045,2046,29399,31240,56686,60616,60895,60903,60904]);
  seen := []; hits := 0; returns := 0; checks := 0;
  for i in ids do
    if i<0 then p := P4Examples[-i]; else p := SmallGroup(512,i); fi;
    if NilpotencyClassOfGroup(p)<3 then continue; fi;
    z := Center(p);
    q := p/z;
    k := IdGroup(q);
    desc := [k[1],k[2],AbelianInvariants(z)];
    if i>0 and desc in P4Pairs then AddSet(seen,desc); fi;
    a := AutomorphismGroup(p);
    checks := checks+1;
    if Size(a)<>512 then continue; fi;
    s := AutSucc(p);
    if IsomorphismGroups(p,s)<>fail then continue; fi;
    hits := hits+1;
    inner := InnerAutomorphismsAutomorphismGroup(a);
    out := Index(a,inner);
    Print("case ",i," pair=",desc," Aut=",Size(s)," Out=",out,"\n");
    if Size(s)<>512 or out*Size(q)<>512 or out>Size(z) then
      ScreenFail(Concatenation("local Out relation at case ",String(i)));
    fi;
    # Test the period-two subcase by looking for an actual return. Growth
    # on the second step alone says nothing about a longer period.
    if P4RequireReturn then
      if Size(AutomorphismGroup(s))<>Size(p) then continue; fi;
      b := AutSucc(s);
      if IsomorphismGroups(p,b)=fail then continue; fi;
      returns := returns+1;
    fi;
    if ForAny(DirectFactorsOfGroup(p),IsAbelian) or Exponent(z)<4 then
      ScreenFail(Concatenation("central restriction at case ",String(i)));
    fi;
    if Size(q)<16 or Size(q)>256 then
      ScreenFail(Concatenation("central index ",String(Size(q))," at case ",String(i)));
    fi;
    if (Size(q)<=64 or (Size(q)=128 and k[2]<=1090)) and not desc in P4Pairs then
      ScreenFail(Concatenation("unlisted pair ",String(desc)," at case ",String(i)));
    fi;
  od;
  Print("Aut orders checked=",checks," nonconstant local hits=",hits,
        " returns=",returns," distinct listed pairs observed=",Length(seen),"\n");
  if hits=0 or Length(seen)<10 then ScreenFail("missing order-512 controls"); fi;
end;;
P4Scan();
ScreenPass();
