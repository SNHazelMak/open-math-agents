SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
G3:=function(g) return CommutatorSubgroup(DerivedSubgroup(g),g);end;;
F3:=function(g) return CommutatorSubgroup(FrattiniSubgroup(g),g);end;;
Pow4:=function(g) return Subgroup(g,Set(AsList(g),x->x^4));end;;
GammaScreen:=function()
  local n,ids,i,g,h,j,x,a,s,u,z,counts,pi,e,k,ss,r;
  for n in [16,32,64,128,256,512] do
    ids:=Set(List([0..Minimum(30,NrSmallGroups(n)-1)],j->
          1+QuoInt(j*(NrSmallGroups(n)-1),Minimum(30,NrSmallGroups(n)-1))));
    counts:=[0,0,0,0,0,0,0,0];
    for i in ids do
      g:=SmallGroup(n,i);
      if IsAbelian(g) then continue;fi;
      k:=G3(g);
      for h in MaximalSubgroups(g){[1..Minimum(4,Length(MaximalSubgroups(g)))]} do
        j:=G3(h);
        if not IsSubset(h,Centre(g)) then
          Assert(0,k=j);
          counts[1]:=counts[1]+1;
        fi;
        u:=Omega(Centre(g),2,1);
        pi:=NaturalHomomorphismByNormalSubgroup(g,u);
        e:=PreImage(pi,Centre(Image(pi)));
        if not IsSubset(h,e) then
          Assert(0,k=j);
          Assert(0,F3(g)=F3(h));
          counts[2]:=counts[2]+1;
          if Size(j)>1 then counts[3]:=counts[3]+1;fi;
        fi;
        # Enumerate a selection of normal elementary S, independently of h.
        ss:=[Omega(Centre(h),2,1)];
        for x in Filtered(AsList(h),x->Order(x)=2 and not x in Centre(h)){[1..Minimum(3,Number(h,x->Order(x)=2 and not x in Centre(h)))]} do
          s:=NormalClosure(g,Subgroup(g,[x]));
          if IsElementaryAbelian(s) and not s in ss then Add(ss,s);fi;
        od;
        for s in ss do
          pi:=NaturalHomomorphismByNormalSubgroup(g,s);
          r:=CommutatorSubgroup(s,g);
          if IsSubset(Centre(g),r) and not IsSubset(h,PreImage(pi,Centre(Image(pi)))) then
            Assert(0,CommutatorSubgroup(k,g)=CommutatorSubgroup(j,h));
            Assert(0,FrattiniSubgroup(k)=FrattiniSubgroup(j));
            Assert(0,FrattiniSubgroup(DerivedSubgroup(g))=FrattiniSubgroup(DerivedSubgroup(h)));
            counts[7]:=counts[7]+1;
            if k<>j then counts[8]:=counts[8]+1;fi;
          fi;
          e:=PreImage(pi,Omega(Centre(Image(pi)),2,1));
          if IsSubset(h,e) then continue;fi;
          if IsSubset(Centre(g),r) then
            Assert(0,Pow4(g)=Pow4(h));
            Assert(0,FrattiniSubgroup(FrattiniSubgroup(g))=FrattiniSubgroup(FrattiniSubgroup(h)));
          fi;
          z:=CommutatorSubgroup(s,h);
          a:=ClosureGroup(j,z);
          Assert(0,IsSubset(a,k));
          Assert(0,IsSubset(ClosureGroup(F3(h),z),F3(g)));
          counts[4]:=counts[4]+1;
          if k<>j then counts[5]:=counts[5]+1;fi;
          if Size(z)>1 and IsSubset(j,z) then counts[6]:=counts[6]+1;fi;
        od;
      od;
    od;
    Print(n," groups ",Length(ids)," [central, second-central, nontrivial, S lift, strict gain, absorbed, fourth, third changed] ",counts,"\n");
  od;
end;;
GammaScreen();
QUIT;
