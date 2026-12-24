# Test the local square-set geometry on actual Case-2 frames even
# without kernel isomorphism. These are implications, not witness tests.
AffineStats:=function() return rec(total:=0,valid:=0,exterior:=0,plane:=0,iso:=0);end;;
AffineTest:=function(p,m,n,s)
 local q,d,t,a,v,h,c,e,i,r,y,k,w,g,z,ms,ab,j;
 s.total:=s.total+1;q:=FData(p,m,n);d:=q.D;t:=q.t;
 if not IsElementaryAbelian(d) or Order(t)<>4 or not t^2 in Centre(p) then return;fi;
 s.valid:=s.valid+1;
 a:=CommutatorSubgroup(d,Group(t));z:=Set(AsList(n),x->x^2);
 Assert(0,z=Union([One(p)],AsList(RightCoset(a,t^2))) and FInv(n)=Size(n)/2);
 ms:=true;ab:=true;
 for i in [1..3] do
  v:=q.m[i];h:=CommutatorSubgroup(d,Group(v));c:=RightCoset(d,v);
  e:=FInv(q.G[i])>FInv(n);w:=Set(AsList(c),x->x^2);
  Assert(0,e=(One(p) in w));
  if e then
   Assert(0,w=Set(AsList(h)));if Size(h)>2 then ab:=false;fi;
  else ms:=false;fi;
 od;
 if not ms then return;fi;
 s.exterior:=s.exterior+1;
 if ab then Assert(0,8*FInv(m)>=5*Size(m));else s.plane:=s.plane+1;fi;
 if IdGroup(m)=IdGroup(n) then s.iso:=s.iso+1; Error("square cut failed");fi;
end;;
AffineRun:=function(n,ids)
 local s,i,p,r,t,m,a,y,j,b,ms;
 s:=AffineStats();
 for i in ids do
  p:=SmallGroup(n,i);a:=AbelianInvariants(p);
  if Length(a)<3 or Maximum(a)<4 then continue;fi;
  ms:=EvKernelsToC4(p);t:=EvTriples(p);
  for r in t[2] do
   y:=r[1];
   for m in ms do
    if ForAny(GeneratorsOfGroup(y),x->not x^2 in m) then AffineTest(p,m,y,s);fi;
   od;
  od;
 od;
 Print("affine order ",n," ",s,"\n");
end;;
