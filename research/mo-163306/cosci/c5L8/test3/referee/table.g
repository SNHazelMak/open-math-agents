SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("lean/L3/yes_leaf_O6/cand_10.g");;

# Independent replay of the H4.5 square table from the seed, plus the
# elementary-stabilization invariance used to compare signatures.

Sig:=function(g)
  local orders, cls;
  orders:=Filtered(AsList(g),x->x^2=One(g));
  cls:=[0,0,0];
  for x in orders do
    if Index(g,Centralizer(g,x))=1 then cls[1]:=cls[1]+1;
    elif Index(g,Centralizer(g,x))=2 then cls[2]:=cls[2]+1;
    elif Index(g,Centralizer(g,x))=4 then cls[3]:=cls[3]+1;
    else Error("unexpected class size"); fi;
  od;
  return List(cls,c->c/Size(g));
end;;

Table:=function()
  local da, p, s, q, z, pi, v, ps, coords, sq, vals, tau, h, u, g, rows, e, ge, sig0;
  da:=O6Mark11(); p:=da[1];
  s:=ClosureGroup(Centre(da[2]),Centre(da[3]));
  Assert(0,Size(s)=16);
  q:=p/s; z:=Centre(q); pi:=NaturalHomomorphismByNormalSubgroup(q,z); v:=Image(pi);
  Assert(0,Size(q)=512 and IsElementaryAbelian(z) and Size(v)=16);
  ps:=Pcgs(q);
  coords:=List([0..15],j->List([0..3],i->QuoInt(j,2^i) mod 2));
  sq:=List(coords,a->Product([1..4],i->ps[i]^a[i])^2);
  vals:=List(sq,x->Sum([1..4],i->ExponentsOfPcElement(ps,x)[[7,8,9,5][i]]*2^(i-1)));
  Print("square map ",vals,"\n");
  Assert(0,vals=[0,2,3,7,0,5,3,0,8,15,15,14,11,11,12,10]);
  tau:=Filtered([0..15],i->vals[i+1]=0);
  Print("square-zero inputs ",tau,"\n");
  Assert(0,tau=[0,4,7]);
  # involution images in V
  Assert(0,Length(Set(Filtered(AsList(q),x->x^2=One(q)),x->Image(pi,x)))=3);
  h:=PreImage(pi,Image(pi,Subgroup(q,ps{[1,2,3]})));
  Print("even hyperplane ",IdGroup(h)," Phi ",Size(FrattiniSubgroup(h))," sig ",Sig(h),"\n");
  Assert(0,IdGroup(h)=[256,27002] and Size(FrattiniSubgroup(h))=8);
  Assert(0,Sig(h)=[1/8,1/8,1/8]);
  rows:=[];
  for u in AllSubgroups(v) do
    if Size(u)<8 then continue; fi;
    g:=PreImage(pi,u);
    Add(rows,[Size(u),Size(FrattiniSubgroup(g)),IdGroup(g),Sig(g)]);
  od;
  Print("hyperplane and whole-space rows:\n");
  for u in rows do
    if u[1]>=8 then Print(u,"\n"); fi;
  od;
  # stabilization does not change Frattini order or the three class fractions
  sig0:=Sig(h);
  for e in [1,2] do
    ge:=DirectProduct(h,ElementaryAbelianGroup(2^e));
    Assert(0,Size(FrattiniSubgroup(ge))=Size(FrattiniSubgroup(h)));
    Assert(0,Sig(ge)=sig0);
  od;
  Print("stabilization signatures unchanged for the even hyperplane\n");
end;;
Table();
QUIT;
