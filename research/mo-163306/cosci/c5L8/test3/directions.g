SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("lean/L3/yes_leaf_O6/cand_10.g");;
DirectionTest:=function()
  local da,p,q,s,z,pi,v,nt,x,a,b,u,cc;
  da:=O6Mark11(); p:=da[1]; s:=ClosureGroup(Centre(da[2]),Centre(da[3]));
  q:=p/s; z:=Centre(q); pi:=NaturalHomomorphismByNormalSubgroup(q,z); v:=Image(pi);
  nt:=Filtered(AsList(v),x->PreImagesRepresentative(pi,x)^2=One(q));
  Assert(0,Length(nt)=3);
  Print("Q exterior test: squaring to 1 mod centre representatives = ",nt,"\n");
  Print("Noncentral breadth profile ",Collected(List(Filtered(AsList(v),x->Order(x)=2),x->Index(q,Centralizer(q,PreImagesRepresentative(pi,x))))),"\n");
  cc:=Filtered(AllSubgroups(v),x->Size(x)>=4);
  for u in cc do
    a:=PreImage(pi,u);
    if IsSubset(DerivedSubgroup(q),FrattiniSubgroup(a)) then continue;fi;
    if Size(u)=4 then
      Assert(0,Length(Set(nt,r->RightCoset(u,r)))<4);
    elif Size(u)=8 then
      b:=Filtered(AsList(FrattiniSubgroup(a)),x->Order(x)=2 and IdGroup(a/Subgroup(a,[x]))=[128,1019]);
      Print("dim3 ",IdGroup(a)[2]," Phi=",Size(FrattiniSubgroup(a))," derived=",Size(DerivedSubgroup(a))," deletions to M=",Length(b)," involution images in hyperplane=",Length(Intersection(nt,AsList(u))),"\n");
    else
      Assert(0,ForAll(AsList(FrattiniSubgroup(a)),function(x)
        local h;
        h:=a/Subgroup(a,[x]); return Index(a,Centre(a))=Index(h,Centre(h));
      end));
    fi;
  od;
end;;
DirectionTest();
QUIT;
