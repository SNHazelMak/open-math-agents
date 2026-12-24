SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("lean/L3/yes_leaf_O6/cand_10.g");;
SeedScreen:=function()
  local da,p,m,n,d,s,pi,q,qm,qn,qd,y0,zz,eta,b,lines,j,a,v,
    e,t,y,z,yy,t0,co,counts;
  da:=O6Mark11(); p:=da[1]; m:=da[2]; n:=da[3]; d:=Intersection(m,n);
  s:=ClosureGroup(Centre(m),Centre(n)); pi:=NaturalHomomorphismByNormalSubgroup(p,s);
  q:=Image(pi); qm:=Image(pi,m); qn:=Image(pi,n); qd:=Image(pi,d);
  Assert(0,IsElementaryAbelian(qd) and Centre(q)=Centre(qn));
  Assert(0,IsSubset(FrattiniSubgroup(qm),DerivedSubgroup(qn)));
  Assert(0,Index(qd,Intersection(qd,Centre(q)))=2);
  Assert(0,Size(FrattiniSubgroup(qm))=8 and Size(FrattiniSubgroup(qn))=4);
  Assert(0,IdGroup(qm)=[128,1019] and IdGroup(qn)=[128,2151]);
  Assert(0,Size(DerivedSubgroup(qm))=4 and Size(DerivedSubgroup(qn))=2);
  Assert(0,IsCyclic(qn/qd) and IsElementaryAbelian(qm/qd));
  Print("Marked quotient: D elementary, [D:D meet Z(Q)]=2, Z(Q)=Z(N), N' <= Phi(M), Frattini sizes 8 and 4.\n");
  y0:=DirectProduct(qm,CyclicGroup(2));
  Assert(0,IdGroup(y0)=[256,27002]);
  zz:=Filtered(AsList(Centre(y0)),x->Order(x)=2);
  lines:=Filtered(zz,z->IdGroup(y0/Subgroup(y0,[z]))=[128,2151]);
  Assert(0,Length(lines)=1 and Number(zz,z->IdGroup(y0/Subgroup(y0,[z]))=[128,1019])=24);
  z:=lines[1]; Assert(0,z in DerivedSubgroup(y0));
  eta:=NaturalHomomorphismByNormalSubgroup(y0,Subgroup(y0,[z])); b:=Image(eta);
  Assert(0,IsElementaryAbelian(Centre(y0)) and IsElementaryAbelian(Centre(b)));
  Assert(0,Index(y0,Centre(y0))=8 and Index(b,Centre(b))=4);
  counts:=[0,0,0];
  for j in NormalSubgroups(b) do
    if Index(b,j)=4 and IsCyclic(b/j) and IsElementaryAbelian(j) then
      a:=PreImage(eta,j);
      counts[1]:=counts[1]+1;
      Assert(0,Index(j,Intersection(j,Centre(b)))=2);
      Assert(0,Size(DerivedSubgroup(a))=2);
      for y in Filtered(AsList(j),x->not x in Centre(b)) do
        yy:=PreImagesRepresentative(eta,y);
        for v in Filtered(AsList(Intersection(j,Centre(b))),x->not x in Image(eta,Centre(y0))) do
          Assert(0,Comm(yy,PreImagesRepresentative(eta,v))=z);
          counts[2]:=counts[2]+1;
        od;
      od;
      for t in AsList(b) do
        if not t^2 in j then
          Assert(0,t^2 in Image(eta,Centre(y0)));
          counts[3]:=counts[3]+1;
        fi;
      od;
    fi;
  od;
  Print("Sibling deletion: cyclic elementary kernels, forced noncommuting pairs, odd squares = ",counts,"\n");
  Assert(0,Minimum(counts)>0);
  # Compare the three derived-line deletions with zero, one or two added directions.
  for e in [0..2] do
    if e=0 then t0:=y0; else t0:=DirectProduct(y0,ElementaryAbelianGroup(2^e)); fi;
    co:=Intersection(DerivedSubgroup(t0),Centre(t0));
    Print("d=",e," derived line signatures [centre, Frattini, inv] = ",
      Collected(List(Filtered(AsList(co),x->Order(x)=2),function(k)
        local h; h:=t0/Subgroup(t0,[k]);
        return [Size(Centre(h)),Size(FrattiniSubgroup(h)),Number(h,a->a^2=One(h))];
      end)),"\n");
  od;
end;;
SeedScreen();
QUIT;
