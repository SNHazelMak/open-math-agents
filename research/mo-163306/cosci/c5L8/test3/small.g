SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Check split and fixed-commutator principles on actual finite 2-groups.
TestSmall:=function()
  local n,ids,i,g,c,fr,z,quot,a,mm,m,d,t,x,dx,counts,b,pi;
  for n in [16,32,64,128,256,512] do
    ids:=[1..Minimum(NrSmallGroups(n),120)];
    if NrSmallGroups(n)>120 then
      ids:=Union(ids,List([1..80],i->1+QuoInt((NrSmallGroups(n)-1)*i,80)));
    fi;
    counts:=[0,0,0,0,0];
    for i in ids do
      g:=SmallGroup(n,i);
      c:=Omega(Centre(g),2,1); fr:=FrattiniSubgroup(g);
      for z in Filtered(AsList(c),u->Order(u)=2){[1..Minimum(5,Size(c)-1)]} do
        quot:=g/Subgroup(g,[z]);
        Assert(0,Size(fr)=Size(FrattiniSubgroup(quot))*Size(Intersection(fr,Subgroup(g,[z]))));
        if not z in fr then
          counts[1]:=counts[1]+1;
          a:=First(MaximalSubgroups(g),h->not z in h);
          Assert(0,a<>fail and Size(ClosureGroup(a,z))=n and Size(Intersection(a,Subgroup(g,[z])))=1);
        else counts[2]:=counts[2]+1;
        fi;
      od;
      if IsAbelian(g) then continue; fi;
      mm:=Filtered(MaximalSubgroups(g),h->IsNormal(g,h) and not IsAbelian(h));
      for m in mm{[1..Minimum(4,Length(mm))]} do
        t:=First(Pcgs(g),u->not u in m);
        b:=Omega(Centre(m),2,1);
        d:=Intersection(m,Centralizer(g,b));
        if b=d or Size(b)=1 then continue;fi;
        # The lemma needs only a t-invariant elementary subgroup central on D.
        # Here D=M and S=B; X is the inverse centre modulo S.
        pi:=NaturalHomomorphismByNormalSubgroup(g,b);
        x:=PreImage(pi,Centre(Image(pi)));
        x:=Intersection(x,d);
        if not IsSubset(ClosureGroup(FrattiniSubgroup(m),b),CommutatorSubgroup(d,Subgroup(g,[t]))) then continue;fi;
        counts[3]:=counts[3]+1;
        dx:=CommutatorSubgroup(x,d);
        Assert(0,IsSubset(Centre(g),dx));
        if Size(dx)>1 then counts[4]:=counts[4]+1;fi;
        if not IsSubset(Centre(g),b) then counts[5]:=counts[5]+1;fi;
      od;
    od;
    Print(n," groups ",Length(ids)," [split, nonsplit, transport, nontrivial, moved] ",counts,"\n");
  od;
end;;
TestSmall();
QUIT;
