SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckEscape:=function()
  local order,ids,i,k,s,l,u,f,bar,pi,inv,j,test,x,counts,t,n,ss;
  for order in [16,32,64,128,256,512] do
    ids:=Set(List([0..Minimum(24,NrSmallGroups(order)-1)],j->
         1+QuoInt(j*(NrSmallGroups(order)-1),Minimum(24,NrSmallGroups(order)-1))));
    counts:=[0,0,0,0,0];
    for i in ids do
      k:=SmallGroup(order,i);
      if IsAbelian(k) then continue;fi;
      ss:=[];
      for n in MaximalSubgroups(k) do
        s:=Omega(Centre(n),2,1);
        if Size(s)>=2 and not s in ss then Add(ss,s);fi;
      od;
      # Also test rank-two actions using the normal elementary 2-centre sections.
      for x in Filtered(AsList(k),x->Order(x)=2 and not x in Centre(k)){[1..Minimum(8,Number(k,x->Order(x)=2 and not x in Centre(k)))]} do
        s:=NormalClosure(k,Subgroup(k,[x]));
        if IsElementaryAbelian(s) and not s in ss then Add(ss,s);fi;
      od;
      for s in ss do
        l:=Centralizer(k,s);
        u:=Intersection(s,Centre(k));
        if Index(s,u)<>2 then continue;fi;
        counts[1]:=counts[1]+1;
        inv:=Filtered(AsList(k),x->Order(x)=2 and not x in l);
        if Size(ClosureGroup(l,Subgroup(k,inv)))<>Size(k) then continue;fi;
        counts[2]:=counts[2]+1;
        pi:=NaturalHomomorphismByNormalSubgroup(k,s); bar:=Image(pi);
        test:=PreImage(pi,Omega(Centre(bar),2,1));
        if IsSubset(l,test) then continue;fi;
        counts[3]:=counts[3]+1;
        if Index(k,l)>=4 then counts[4]:=counts[4]+1;fi;
        f:=FrattiniSubgroup(k);
        Assert(0,IsSubset(u,CommutatorSubgroup(test,k)) or
             ForAll(Filtered(AsList(test),x->not x in l),x->ForAll(Pcgs(k),a->Comm(x,a) in u)));
        Assert(0,IsSubset(u,Intersection(s,f)) and IsSubset(Centralizer(k,f),test));
        if Size(Intersection(s,f))>1 then counts[5]:=counts[5]+1;fi;
      od;
    od;
    Print(order," sampled ",Length(ids)," [movement, generated, escape, rank-two+, nontrivial intersection] ",counts,"\n");
  od;
end;;
CheckEscape();
QUIT;
