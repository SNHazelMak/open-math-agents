Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Extend the power/commutator pattern of the library seeds at m=4 and 7:
# [t,a]=w, [w,a]=1, w^2=a^(n/2). Write w=a^(n/4)c with c an involution.
C7Member := function(m)
  local n, base, a, c, w, action, t, h, p, seed, iso;
  n := 2^m;
  base := AbelianGroup(IsPcGroup,[n,2]);
  a := GeneratorsOfGroup(base)[1];
  c := GeneratorsOfGroup(base)[2];
  w := a^(n/4)*c;
  action := GroupHomomorphismByImages(base,base,[a,c],[a*w^-1,c*w^2]);
  t := CyclicGroup(2);
  h := GroupHomomorphismByImages(t,Group(action),GeneratorsOfGroup(t),[action]);
  p := SemidirectProduct(t,h,base);
  if m = 4 or m = 7 then
    if m = 4 then seed := SmallGroup(64,31);
    else seed := SmallGroup(512,2014); fi;
    iso := GroupHomomorphismByImages(p,seed,
      [Image(Embedding(p,2),a),Image(Embedding(p,1),GeneratorsOfGroup(t)[1])],
      [Pcgs(seed)[1],Pcgs(seed)[2]]);
    if iso = fail or not IsBijective(iso) then
      ScreenFail(Concatenation("family seed mismatch m=",String(m)));
    fi;
    return seed;
  fi;
  return p;
end;;

# Two involutions with product of order four generate D8. Surjectivity
# from their product with the two central factors proves the splitting.
C7CheckSplit := function(g)
  local z, inv, r, s, u, v;
  z := Center(g);
  inv := Filtered(AsList(g),x -> Order(x)=2);
  r := First(inv,x -> not x in z);
  if r = fail then ScreenFail("no noncentral reflection"); fi;
  s := First(inv,x -> Order(r*x)=4);
  u := First(AsList(z),x -> Order(x)=32);
  if s = fail or u = fail then ScreenFail("missing D8 or C32"); fi;
  v := First(inv,x -> x in z and Size(Group(r,s,u,x))=Size(g));
  if v = fail or Size(g) <> 8*32*2 then ScreenFail("Aut(P7) does not split as claimed"); fi;
end;;

C7Tower := function(m,expected)
  local p, a, b, orders;
  p := C7Member(m);
  a := AutSucc(p);
  if m = 7 then C7CheckSplit(a); fi;
  if AbelianInvariants(Center(p)) = AbelianInvariants(Center(a)) then
    ScreenFail(Concatenation("centers do not exclude first return m=",String(m)));
  fi;
  b := AutSucc(a);
  orders := [Size(p),Size(a),Size(b)];
  if Length(expected) = 4 then Add(orders,Size(AutomorphismGroup(b))); fi;
  Print("m=",m," orders=",orders,"\n");
  if orders <> expected then
    ScreenFail(Concatenation("tower m=",String(m)," expected ",String(expected)));
  fi;
end;;

C7Member(4);;
C7Tower(7,[512,512,32768,2^41]);
C7Tower(8,[1024,1024,65536,2^42]);
C7Tower(9,[2048,2048,131072]);
ScreenPass();
