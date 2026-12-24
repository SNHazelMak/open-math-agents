SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("lean/L3/yes_leaf_O6/cand_10.g");;
FirstScreen:=function()
  local da,p,m,n,s,pi,q,qm,qn,qq,x,h,mats,labels,i,roots,yy,counts,
    a,l,t,r,ps,idx,u,nt;
  da:=O6Mark11(); p:=da[1]; m:=da[2]; n:=da[3];
  s:=ClosureGroup(Centre(m),Centre(n)); pi:=NaturalHomomorphismByNormalSubgroup(p,s);
  q:=Image(pi); qm:=Image(pi,m); qn:=Image(pi,n);
  qq:=List(da[4],a->Image(pi,ClosureGroup(n,a)));
  counts:=[];
  for i in [1..3] do
    x:=qq[i]; h:=Intersection(x,qm);
    roots:=Filtered(AsList(h),z->Order(z)=2);
    Add(counts,[Size(h),Size(Subgroup(h,roots)),AbelianInvariants(x),Size(FrattiniSubgroup(x)),Size(DerivedSubgroup(x))]);
    Assert(0,IsCyclic(x/h) and Index(x,h)=4);
  od;
  Print("Lines [H, T(H), abelianization, Phi, derived] ",counts,"\n");
  Assert(0,counts[3][1]=counts[3][2] and Number(counts[2][3],x->x>=4)=2);
  h:=Intersection(qm,qq[3]);
  x:=Pcgs(q);
  yy:=[x[1]*x[2]*x[3]*x[5],x[3],x[6],x[7],x[8],x[9]];
  Assert(0,ForAll(yy,a->Order(a)=2) and Subgroup(q,yy)=h);
  # Test arbitrary markings of these two kernel types within the order-512 base.
  ps:=Filtered(NormalSubgroups(q),a->Index(q,a)=4);
  mats:=Filtered(ps,a->IsCyclic(q/a) and IdGroup(a)=[128,1019]);
  labels:=Filtered(ps,a->IsElementaryAbelian(q/a) and IdGroup(a)=[128,2151]);
  Print("Possible kernel counts ",Length(mats)," ",Length(labels),"\n");
  nt:=[];
  for a in mats do for l in labels do
    if Size(ClosureGroup(a,l))<>Size(q) then continue;fi;
    t:=Filtered(MaximalSubgroups(q),u->IsSubset(u,l));
    r:=Intersection(a,l);
    idx:=[IsElementaryAbelian(r),Maximum(List(t,x->Number(AbelianInvariants(x),u->u>=4))),
          Minimum(List(t,x->Index(Intersection(a,x),Subgroup(Intersection(a,x),
            Filtered(AsList(Intersection(a,x)),u->Order(u)=2)))))];
    Add(nt,idx);
  od;od;
  Print("All generating pairs [elementary D, max abel rank4, min T index] ",Collected(nt),"\n");
end;;
FirstScreen();
QUIT;
