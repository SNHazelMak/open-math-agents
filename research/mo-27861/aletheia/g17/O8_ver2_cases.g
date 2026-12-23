# Stress-test the Frattini obstructions on actual commuting products,
# not claimed to be automorphism groups.
V2product:=function(n,i,t,tag)
  local g,d,left,right,c,v,rel,ep,a,ii,tt,x,cap;
  g:=SmallGroup(n,i);
  d:=DirectProduct(g,t);
  left:=Embedding(d,1); right:=Embedding(d,2);
  c:=IndependentGeneratorsOfAbelianGroup(Centre(g));
  v:=IndependentGeneratorsOfAbelianGroup(Centre(t));
  v:=List(v,b->b^(Order(b)/3));
  rel:=Subgroup(d,List([1..Length(c)],j->Image(left,c[j])/Image(right,v[j])));
  ep:=NaturalHomomorphismByNormalSubgroup(d,rel);
  a:=Image(ep);
  ii:=Image(ep,Image(left)); tt:=Image(ep,Image(right));
  if Size(a)<>6561 or Size(ii)<>n or Size(tt)<>Size(t)
     or Centralizer(a,ii)<>tt then Error("commuting product"); fi;
  cap:=Intersection(Centre(a),FrattiniSubgroup(a));
  if n=729 then
    x:=First(MaximalSubgroups(tt),b->IsElementaryAbelian(b)
                            and IsSubgroup(b,Centre(ii)));
    if x=fail or not IsSubgroup(x,cap) then Error("index three branch"); fi;
  else
    if Centre(a)<>tt or cap<>ClosureGroup(Intersection(Centre(ii),
       FrattiniSubgroup(ii)),FrattiniSubgroup(tt)) then Error("IX branch"); fi;
  fi;
  if Exponent(cap)>3 then Error("unexpected exponent"); fi;
  Print(n,"/",i," ",tag,": exp centre=",Exponent(Centre(a)),
        " exp intersection=",Exponent(cap),"\n");
end;;
for i in [300,370] do
  V2product(729,i,AbelianGroup([9,3,3]),"C9 x C3^2");
  V2product(729,i,DirectProduct(SmallGroup(27,3),CyclicGroup(3)),"nonabelian T");
od;
V2product(243,2,AbelianGroup([9,9,3,3]),"C9^2 x C3^2");
Print("V2 products complete\n");
QUIT_GAP(0);
