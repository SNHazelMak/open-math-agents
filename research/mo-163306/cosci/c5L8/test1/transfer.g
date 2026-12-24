# A kernel-local test: C_N(y) is the possible image of D under f.
TransferTest:=function(n,ids)
 local stats,id,g,y,c,w,d,a,b,j,ca,cb,z,t,v,inside,outside,alpha;
 stats:=[0,0,0,0,0,0,0,0,0];
 for id in ids do
  g:=SmallGroup(n,id);
  if Maximum(AbelianInvariants(g))<4 or Size(DerivedSubgroup(g))<4 then continue;fi;
  w:=FBS(g);
  if Size(w)<4 then continue;fi;
  for y in Filtered(AsList(g),x->Order(x)=2) do
   if not ForAll(GeneratorsOfGroup(g),x->Comm(y,x) in w) then continue;fi;
   c:=Centralizer(g,y);
   if Index(g,c)<>4 then continue;fi;
   stats[1]:=stats[1]+1;
   b:=Omega(c,2,1);
   for d in EvKernelsToC4(g) do
    if not IsSubgroup(d,w) then continue;fi;
    a:=Omega(d,2,1); if Size(a)<>Size(b) then continue;fi;
    stats[2]:=stats[2]+1;
    j:=Intersection(a,b); ca:=FBS(a);cb:=FBS(b);
    if y in d then
     if y in ca then Assert(0,a=b);stats[3]:=stats[3]+1;
     elif Size(ca)=Size(cb) then
      Assert(0,IsSubgroup(j,ca) and IsSubgroup(j,cb) and ca<>cb);
      stats[4]:=stats[4]+1;
      if FrattiniSubgroup(a)<>FrattiniSubgroup(b) then stats[5]:=stats[5]+1;fi;
     fi;
     continue;
    fi;
    stats[6]:=stats[6]+1;
    Assert(0,Size(b)=2*Size(j) and j=Omega(Intersection(c,d),2,1));
    Assert(0,Size(j)*2=Size(a) and Size(cb)=2*Size(FBS(j)));
    if Size(ca)<>Size(cb) then continue;fi;
    stats[7]:=stats[7]+1;
    Assert(0,Size(Intersection(ca,j))*2=Size(ca) and Intersection(ca,j)=FBS(j));
    Assert(0,ClosureGroup(j,ca)=a and FrattiniSubgroup(a)=FrattiniSubgroup(b));
    Assert(0,DerivedSubgroup(a)=DerivedSubgroup(b));
    Assert(0,FInv(d)=2*FInv(Intersection(c,d)));
    t:=Omega(g,2,1);
    if IsSubgroup(a,DerivedSubgroup(d)) then Assert(0,IsSubgroup(j,FrattiniSubgroup(t)));fi;
    if y in Centre(a) or IsSubgroup(Centralizer(g,y),a) then Error("lost the commutator");fi;
    Assert(0,Size(CommutatorSubgroup(a,b))=2);
    z:=First(AsList(ca),v->not v in j);
    Assert(0,CommutatorSubgroup(Group(z),b)=CommutatorSubgroup(a,b));
    inside:=Filtered(AsList(d),v->v^2=One(g));
    outside:=Filtered(AsList(g),v->v^2=One(g) and not v in d);
    alpha:=Comm(y,z);
    Assert(0,2*Number(outside,v->Comm(y,v)=One(g))=Length(inside));
    Assert(0,2*Number(inside,v->Comm(y,v)=alpha)=Length(inside));
    if IdGroup(c)=IdGroup(d) then stats[8]:=stats[8]+1;fi;
    if t=ClosureGroup(a,y) then stats[9]:=stats[9]+1;fi;
   od;
  od;
 od;
 Print("transfer ",n," ",stats,"\n");
end;;
