# From research/mo-163306, read a candidate and evaluate O6eqInspect(cand_1Mark()).
SizeScreen([4000,24]);;
Read("evolve/evaluate.g");;
O6eqInspect := function(row)
  local p,m,n,d,gs,ee,pc,f,l,tight,cd,groups,hk,tors,inv,der,r,top;
  p:=row[1]; m:=row[2]; n:=row[3]; d:=Intersection(m,n);
  gs:=List(row[4],x->ClosureGroup(n,x));
  pc:=Pcgs(p); ee:=Subgroup(p,pc{[6..Length(pc)]});
  Assert(0,IsNormal(p,ee) and IsAbelian(ee) and IsCyclic(p/m) and
     IsElementaryAbelian(p/n) and Index(p,m)=4 and Index(p,n)=4 and Index(p,d)=16);
  groups:=Concatenation([m,n],gs);
  inv:=List(groups,EvInv);
  tors:=x->Number(x,y->Order(y)<=2);
  der:=List(groups,DerivedSubgroup);
  Print("roots=",List(groups,tors)," derived=",List(der,Size),
    " d(P)=",RankPGroup(p)," MN diff=",Filtered([1..14],i->inv[1][i]<>inv[2][i]),
    " G diff=",List([[3,4],[3,5],[4,5]],w->Filtered([1..14],i->inv[w[1]][i]<>inv[w[2]][i])),
    " profiles=",List(inv,v->v[11]),"\n");
  Print("abelianizations=",List(groups,AbelianInvariants)," centres=",List(groups,x->AbelianInvariants(Centre(x))),
    " LCS=",List(groups,x->List(LowerCentralSeries(x),Size)),"\n");
  f:=NaturalHomomorphismByNormalSubgroup(p,ee);
  l:=List(AllSubgroups(Image(f)),v->PreImage(f,v));
  if ForAny(l,v->Index(ee,Centralizer(ee,v))<Index(v,ee)) then
    Print("CD bound not tight on E\n"); return;
  fi;
  tight:=Filtered(l,v->Index(ee,Centralizer(ee,v))=Index(v,ee));
  cd:=function(x)
    local h,y;
    h:=ee;
    for y in tight do if IsSubset(x,y) then h:=ClosureGroup(h,y); fi; od;
    Assert(0,Size(h)*Size(Centralizer(x,h))=Size(ee)^2);
    return [h,Centralizer(x,h)];
  end;
  hk:=List(Concatenation(groups,[d]),cd);
  top:=List(hk,x->x[1]);
  r:=List(Concatenation([p,d],groups),x->tors(Centre(x)));
  Print("CD H/E=",List(top,x->Index(x,ee))," K roots=",List(hk,x->tors(x[2])),
    " projections=",List(top{[1,2]},x->Index(x,Intersection(x,d))),
    " distinct=",Length(Set(hk{[3..5]},x->x[2]))," elementary centre orders=",r,"\n");
end;;
