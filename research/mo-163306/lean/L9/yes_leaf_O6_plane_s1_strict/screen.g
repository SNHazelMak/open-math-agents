# Run from the problem directory in GAP. Check the projected dichotomy on
# every two-coordinate target and check the root obstruction on the L3 seed.
SizeScreen([4000,24]);;
L9SquareTest:=function()
  local a,z,k,col,p,g,T,v,zero,pure,mixed,stats,d;
  a:=GeneratorsOfGroup(FreeGroup(5));
  z:=[a[1]^0,a[4],a[5],a[4]*a[5]];
  stats:=[0,0,0,0,0];
  for d in Tuples([1..4],5) do
    col:=SingleCollector(a,2);
    for k in [1..3] do
      if d[k]<>1 then SetPower(col,k,z[d[k]]); fi;
    od;
    for k in [1,2] do
      if d[3+k]<>1 then SetConjugate(col,3,k,a[3]*z[d[3+k]]); fi;
    od;
    if not IsConfluent(col) then Error("quadratic overlap"); fi;
    p:=GroupByRws(col); g:=Pcgs(p); T:=g[3]; v:=[g[1],g[2],g[1]*g[2]];
    zero:=One(p);
    pure:=List(v,x->x^2=zero);
    mixed:=List(v,x->(x*T)^2=zero);
    stats[1]:=stats[1]+1;
    if ForAny([1..3],k->not pure[k] and not mixed[k]) then continue; fi;
    stats[2]:=stats[2]+1;
    if T^2<>zero and not ForAll(mixed,x->x) then continue; fi;
    stats[3]:=stats[3]+1;
    if T^2<>zero or not (ForAll(pure,x->x) or ForAll(mixed,x->x)) then Error("dichotomy"); fi;
    if ForAll(pure,x->x) then stats[4]:=stats[4]+1; fi;
    if ForAll(mixed,x->x) then stats[5]:=stats[5]+1; fi;
  od;
  Print("models, projected, compatible, pure, mixed ",stats,"\n");
end;
L9SquareTest();
Read("lean/L3/yes_leaf_O6/cand_10.g");;
L9Seed:=function()
  local d,p,g,m,n,K,D,J,z,lines,x,s,e,counts,proj,tau,ch;
  d:=O6Mark11(); p:=d[1]; m:=d[2]; n:=d[3]; g:=Pcgs(p);
  D:=Intersection(m,n); K:=ClosureGroup(m,g[5]);
  J:=ClosureGroup(FrattiniSubgroup(D),CommutatorSubgroup(K,D));
  z:=Subgroup(p,g{[12,13]});
  lines:=List(g{[1..3]},x->RightCoset(n,x));
  counts:=List(lines,h->Number(AsList(h),x->x^2=One(p)));
  proj:=List(lines,h->Number(AsList(h),x->x^2 in z));
  if counts<>[0,0,192] or proj<>[0,0,512] then Error("seed roots"); fi;
  x:=g[3]*g[6];
  tau:=Set(Elements(Subgroup(p,[g[5],g[9]])),b->(x*b)^2);
  if tau<>Set(Elements(z)) then Error("rank-two square correction"); fi;
  e:=CyclicGroup(IsPcGroup,4); s:=MinimalGeneratingSet(e)[1];
  ch:=GroupHomomorphismByImages(K,e,g{[1,2,3,5,6,7,8,9,10,11,12,13]},
         [s,s,s^0,s^0,s^0,s^0,s^2,s^0,s^2,s^2,s^0,s^0]);
  if ch=fail or Size(Image(ch))<>4 or Size(Image(ch,Intersection(n,K)))>2 then Error("character"); fi;
  Print("seed actual and modulo Z ",counts," ",proj,"; correction rank ",LogInt(Size(tau),2),
      "; |J| ",Size(J),"; parity character lift order ",Size(Image(ch)),"\n");
end;
L9Seed();

# Model K = J_D intersect E in the line problem: E has basis
# k,w,i1,i2,a,z1,z2,r. Test every vector compatible with K's
# disjointness from the new colours and invariance under e,h0,h1,h2.
L9ColourTest:=function()
  local e,delta,u,candidates,k,n;
  e:=ElementaryAbelianGroup(256);
  u:=Pcgs(e);
  delta:=function(x)
    local v;
    v:=ExponentsOfPcElement(u,x);
    return [u[5]^v[1],(u[6]*u[7])^v[2],u[6]^(v[2]+v[3]),u[7]^(v[2]+v[4])];
  end;
  candidates:=Filtered(Elements(e),x->ForAll(delta(x),IsOne));
  if Size(candidates)<>16 then Error("fixed space"); fi;
  n:=0;
  for k in AllSubgroups(Group(candidates)) do
    if u[5] in k or Size(Intersection(k,Group(u[6],u[7])))>1 then continue; fi;
    if not IsSubset(Group(u{[5..8]}),k) then Error("missing bottom containment"); fi;
    n:=n+1;
  od;
  Print("local colour fixed-space controls ",n,"\n");
end;
L9ColourTest();
QUIT;
