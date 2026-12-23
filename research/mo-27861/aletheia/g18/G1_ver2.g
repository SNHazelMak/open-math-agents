Read("census.g");;

G1V2 := function()
  local n, ids, census, i, p, z, r, b, phi, g, e, a, q, u, w, d, k, t,
        h, hw, hd, idx, restriction, outer, perm, check, stats, maps, common,
        powers, hom, cc, chars, inPhi, examples;
  stats := rec(total:=0, small:=0, above:=0, contained:=0, outside2:=0,
               outsideMore:=0, fixed:=0, topRatio:=0, ratioStrict:=0,
               smallExponent:=0, kernels:=0, out2:=[], tight:=[]);
  examples := [[128,742],[128,749],[128,763],[128,912],[128,922],
               [256,3000],[256,3002],[256,28046],[256,28047],
               [512,2014],[512,2015],[512,2016]];
  hom := function(source,target)
    local elts;
    elts:=Elements(target);
    return Product(AbelianInvariants(source), l -> Number(elts, v -> v^l=One(target)));
  end;
  check := function(ok,msg)
    if not ok then Error([n,i]," ",msg); fi;
  end;
  for n in [8,16,32,64,128,256,512] do
    if n<=64 then
      ids:=[1..NrSmallGroups(n)]; census:=CensusOrders(n);
    else
      ids:=List(Filtered(examples, v->v[1]=n),v->v[2]);
    fi;
    for i in ids do
      p:=SmallGroup(n,i);
      if IsAbelian(p) then continue; fi;
      stats.total:=stats.total+1;
      z:=Centre(p); r:=DerivedSubgroup(p); b:=Intersection(z,r);
      phi:=FrattiniSubgroup(p); g:=MinimalGeneratingSet(p); e:=Exponent(z);
      inPhi:=IsSubgroup(phi,z);
      if n<=64 then
        a:=AutomorphismGroupSolvableGroup(p);
        check(Size(a)=census[i],"solvable automorphism algorithm vs census");
        stats.small:=stats.small+1;
      else
        a:=AutomorphismGroup(p);
        stats.above:=stats.above+1;
      fi;
      # Recover the centre action directly as a permutation group on its points.
      outer:=Size(a)/Index(p,z);
      t:=AsSSortedList(z);
      perm:=List(GeneratorsOfGroup(a), f -> PermList(List(t,v->PositionSorted(t,Image(f,v)))));
      restriction:=Size(Group(perm));
      check(IsInt(outer/(2*restriction)),"Webb centre-fixing index");
      if not inPhi then
        check(restriction>=2 and outer>=4,"C");
        if e=2 then stats.outside2:=stats.outside2+1;
        else stats.outsideMore:=stats.outsideMore+1; fi;
      fi;
      q:=NaturalHomomorphismByNormalSubgroup(p,r); u:=Image(q);
      w:=p/ClosureGroup(z,r); d:=Length(g);
      h:=hom(u,z); hw:=hom(w,z); hd:=hom(w,b);
      # Enumerate the actual commutator characters by generator values.
      cc:=Filtered(Elements(p),v->ForAll(g,s->Comm(v,s) in z));
      chars:=Set(cc,v->List(g,s->Comm(v,s)));
      k:=Length(chars);
      check(k*Size(z)=Length(cc) and k=Size(Centre(p/z)) and k<=hd and
            ForAll(chars,c->ForAll(c,v->v in b)),"B");
      if inPhi then
        stats.contained:=stats.contained+1;
        check(h<=outer*k,"A");
        if Exponent(u)>=e then
          check(h>=Size(z)*2^(d-1),"A exponent");
        else stats.smallExponent:=stats.smallExponent+1; fi;
      fi;
      # Test the separation and Hom-index steps without requiring Out order two.
      maps:=AllHomomorphisms(u,CyclicGroup(e));
      common:=Filtered(Elements(u),v->ForAll(maps,f->IsOne(Image(f,v))));
      powers:=Set(Elements(u),v->v^e);
      check(Set(common)=powers,"intersection of cyclic kernels");
      stats.kernels:=stats.kernels+Length(maps);
      idx:=Index(z,b);
      if Exponent(w)>=e then
        check(IsInt(hw/(hd*idx)),"Hom index");
        stats.topRatio:=stats.topRatio+1;
        if hw>hd*idx then stats.ratioStrict:=stats.ratioStrict+1; fi;
      fi;
      if restriction=1 then
        stats.fixed:=stats.fixed+1;
        check(inPhi and h=hw and ForAll(t,v->Image(q,v) in powers),"D3");
      fi;
      if outer=2 then
        Add(stats.out2,[n,i]);
        check(restriction=1 and inPhi and h=hw and hw<=2*k and k<=hd,"D1-4");
        check(idx<=2 and 2*Exponent(b)>=e,"centre index");
        if Exponent(u)>=e then
          check(k>=Size(z)*2^(d-2) and Size(z)*2^(d-1)<=Size(a),"D5 / logarithmic bounds");
          if k=Size(z)*2^(d-2) then Add(stats.tight,[n,i]); fi;
        fi;
      fi;
    od;
    Print("through ",n,": ",stats.total,"\n");
  od;
  Print(stats,"\n");
  if stats.out2<>[[8,3],[16,8]] or stats.tight<>[[16,8]] or
     Minimum(stats.smallExponent,stats.outside2,stats.outsideMore,stats.ratioStrict)=0 then
    Error("missing edge controls");
  fi;
  Print("G1 VER2 PASS\n");
end;;
G1V2();
QUIT;
