SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
nowR:=function()
  if IsBoundGlobal("NanosecondsSinceEpoch") then return QuoInt(CallFuncList(ValueGlobal("NanosecondsSinceEpoch"),[]),1000000); fi;
  return Runtime();
end;;
startR:=nowR();;
tagR:=[];;
statR:=rec(markings:=0,unions:=0,squeeze:=0,kernels:=0,ceLines:=0,split:=0,axes:=0,
  outside:=0,centralZ:=0,zeroB:=0,nonzeroB:=0,injective:=0,mixed:=0,nontrivialU:=0,
  third:=0,centralizer:=0,largeThird:=0,markedJ2:=0,centreCounter:=0);;
okR:=function(x,label)
  if not x then Print("FAILED ",tagR," ",label,"\n"); QUIT_GAP(1); fi;
end;;
rootsR:=x->Filtered(AsList(x),y->IsOne(y^2));;
torR:=x->Group(rootsR(x));;
bR:=x->rootsR(Centre(x));;
fourR:=x->Set(List(AsList(x),y->y^4));;
testR:=function(p,m,n,d,gs)
  local h,f,r,j,k,ups,fn,vals,tn,tm,td,z,a,a0,us,bs,cs,t,s,u,v,g,w,gd,uv,uvs,i,ce,
       equal4,ph,qd,c,b,ker,im,x,w0,ev,cm,gs3,gg,e,ys,ctr,tc,ii,ls,nz,y,sp,gen,x0,c0,ar,order;
  if nowR()-startR>190000 then Print("Guard ",tagR," cumulative ",statR,"\n"); QUIT_GAP(0); fi;
  statR.markings:=statR.markings+1;
  if Intersection(Centre(m),Centre(n))<>Centre(p) then
    if statR.centreCounter=0 then
      Print("Strict centre inclusion ",tagR," |Z(M) intersect Z(N)|,|Z(P)|: ",[Size(Intersection(Centre(m),Centre(n))),Size(Centre(p))],"\n");
    fi;
    statR.centreCounter:=statR.centreCounter+1;
  fi;
  for fn in [torR,FrattiniSubgroup,x->Group(fourR(x)),x->Group(Filtered(AsList(x),y->IsOne(y^4)))] do
    vals:=List(gs,fn); ups:=fn(p); statR.unions:=statR.unions+1;
    okR(ClosureGroup(ClosureGroup(vals[1],vals[2]),vals[3])=ups,"union");
    if ForAll(vals,x->Size(x)=Size(fn(n))) and Size(fn(n))=Size(fn(m)) then
      statR.squeeze:=statR.squeeze+1;
      okR(fn(n)=ups and fn(m)=ups and ForAll(vals,x->x=ups),"squeeze");
    fi;
  od;
  h:=DerivedSubgroup(m); f:=DerivedSubgroup(n); r:=ClosureGroup(h,f); j:=Intersection(h,f);
  if not IsSubgroup(Centre(m),h) or not IsSubgroup(Centre(n),f) or Exponent(h)>2 or Exponent(f)>2 then return; fi;
  statR.kernels:=statR.kernels+1; ce:=IsSubgroup(Centre(p),r);
  k:=ClosureGroup(m,FrattiniSubgroup(p));
  okR(IsSubgroup(Centre(d),r) and IsSubgroup(Centre(p),j) and Exponent(r)<=2 and
      IsSubgroup(j,CommutatorSubgroup(r,p)) and IsSubgroup(r,DerivedSubgroup(k)),"Step 0");
  okR(ForAll(AsList(k),x->ForAll(GeneratorsOfGroup(k),y->(x*y)^4=x^4*y^4)) and
      IsAbelian(Group(fourR(k))),"Step 1 fourth homomorphism");
  sp:=Filtered(AsList(k),x->IsOne(x^4)); okR(Length(sp)=Size(Group(sp)),"Step 1 subgroup");
  t:=First(AsList(n),x->not x^2 in d and IsOne(x^4));
  equal4:=Number(AsList(m),x->IsOne(x^4))=Number(AsList(n),x->IsOne(x^4));
  if equal4 and Length(rootsR(m))=Length(rootsR(n)) and ForAll(gs,g->Length(rootsR(g))>Length(rootsR(n))) then
    statR.outside:=statR.outside+1;
    okR(ClosureGroup(Group(sp),d)=k and t<>fail,"Step 1 axis");
  fi;
  if t=fail then return; fi;
  statR.axes:=statR.axes+1; s:=t^2; tn:=torR(n); tm:=torR(m); td:=torR(d); z:=First(bR(tm),x->not x in d);
  okR(s in Centre(n) and tn=ClosureGroup(td,s) and Size(tn)=2*Size(td),"T(N)");
  if Size(tm)=Size(tn) and Length(bR(tm))=Length(bR(tn)) then
    statR.centralZ:=statR.centralZ+1;
    okR(z<>fail and tm=ClosureGroup(td,z) and Intersection(tm,d)=td,"Step 2 z");
  fi;
  us:=List(gs,g->First(AsList(Intersection(g,m)),x->not x in d));
  bs:=List(us,u->Comm(s,u)); cs:=List(us,u->Comm(u,t));
  a:=bR(d); a0:=Filtered(a,x->IsOne(Comm(x,t)));
  okR(IsSubset(a0,AsList(f)) and Length(bR(n))=2*Length(a0),"A0 and B(N)");
  ls:=List(us,u->Set(List(a0,x->Comm(x,u))));
  nz:=ForAll(bs,b->not IsOne(b));
  if nz then
    statR.injective:=statR.injective+1;
    okR(Length(Set(bs))=3,"distinct b");
    if z<>fail and Length(Set(List(gs,g->Length(bR(g)))))=1 then
      okR(IsSubset(AsList(Centre(p)),a0) and IsSubgroup(Centre(p),f),"Step 3 F central");
    fi;
  fi;
  if ce then
    ph:=fourR(d); qd:=Number(AsList(d),x->IsOne(x^4));
    okR(ForAll(AsList(d),x->x^2 in Centre(p)) and ForAll(AsList(m),x->
      x^4 in Centre(p) and IsOne(Comm(x,t)^4) and (s*x)^2=x^2*Comm(s,x) and
      (t*x)^4=x^4*Comm(x,t)^2 and (t^-1*x)^4=x^4*Comm(x,t)^2),"CE powers");
    okR(fourR(n)=ph and (equal4=(fourR(m)=ph)),"CE kernel fourth image");
  fi;
  uvs:=[]; gs3:=[];
  for i in [1..3] do
    g:=gs[i]; u:=us[i]; c:=cs[i]; b:=bs[i]; gd:=DerivedSubgroup(g); ev:=Intersection(g,k);
    okR(b in r and b=c^2*Comm(c,t) and (IsOne(c^2)=(Exponent(gd)<=2)) and
        ForAll(AsList(d),x->Comm(s,u*x)=b and Comm(u*x,t)^2=c^2),"Step 2 lifts");
    if ce and equal4 then
      statR.ceLines:=statR.ceLines+1;
      im:=Collected(List(AsList(g),x->x^4));
      okR(Group(fourR(g))=ClosureGroup(Group(ph),c^2) and
        List(Filtered(im,x->x[2]=Maximum(List(im,y->y[2]))),x->x[1])=ph,"CE maximal fibers");
      if c^2 in ph then okR(ForAll(im,x->x[2]=8*qd),"unsplit fibers");
      else statR.split:=statR.split+1;
        okR(ForAll(im,x->(x[1] in ph and x[2]=6*qd) or (not x[1] in ph and x[2]=2*qd)),"split fibers");
      fi;
    fi;
    if z<>fail and z in g then
      okR(IsOne(c^2) and Length(ls[i])=1 and Length(Set(ls{Difference([1..3],[i])}))=1,"Step 2 distinguished lift");
      if IsOne(b) and Size(tm)=2*Size(td) then
        statR.zeroB:=statR.zeroB+1;
        okR(Length(bR(torR(g)))=4*Length(bR(td)),"Step 2 zero line");
      fi;
    fi;
    if not IsOne(b) then
      statR.nonzeroB:=statR.nonzeroB+1;
      okR(Length(bR(torR(g)))<=2*Length(bR(td)) and Length(bR(g))*Size(Group(Concatenation(ls[i],[b])))=2*Length(a0)
        and Length(bR(ev))*Size(Group(Concatenation(List(a,x->Comm(x,u)),[b])))=2*Length(a),"Step 2-3 center counts");
    fi;
    if not IsSubgroup(Centre(p),f) then continue; fi;
    statR.mixed:=statR.mixed+1;
    uv:=CommutatorSubgroup(Group(c),d); Add(uvs,uv);
    if Size(uv)>1 then statR.nontrivialU:=statR.nontrivialU+1; fi;
    okR(IsSubgroup(j,uv) and ForAll(AsList(d),x->Comm(c,x)=Comm(Comm(x,u),t)),"Step 4 mixed");
    w:=First(rootsR(g),x->not x in n);
    if w=fail or not IsOne(c^2) then continue; fi;
    if w in m then x0:=w; else x0:=s*w; fi;
    c0:=Comm(x0,t);
    w0:=ClosureGroup(f,CommutatorSubgroup(d,Group(x0))); gg:=CommutatorSubgroup(gd,g);
    Add(gs3,gg); statR.third:=statR.third+1;
    okR(IsOne(Comm(c0,x0)) and gd=ClosureGroup(w0,c0) and gg=ClosureGroup(uv,b) and IsSubgroup(Centre(p),gg),"Step 4 third");
    if not IsOne(b) then
      statR.centralizer:=statR.centralizer+1;
      ctr:=Centralizer(g,gd);
      if Size(uv)=1 then okR(ctr=ev,"Step 4 even subgroup");
      else
        okR(ctr=ClosureGroup(ClosureGroup(Centralizer(d,c0),s),x0),"mixed centralizer");
        if Size(gg)>2 then
          statR.largeThird:=statR.largeThird+1;
          okR(Set(Filtered(AsList(gd),h0->Index(g,Centralizer(g,h0))<=2))=Set(AsList(w0)) and Centralizer(g,w0)=ev,"intrinsic even subgroup extension");
        fi;
      fi;
    fi;
  od;
  if IsSubgroup(Centre(p),f) then
    okR(bs[1]*bs[2]=bs[3] and ForAll(AsList(d),x->Comm(cs[1],x)*Comm(cs[2],x)=Comm(cs[3],x)),"b and mu additive");
    if nz and Length(gs3)=3 and Length(Set(List(gs3,Size)))=1 and Size(j)=2 and ForAny(uvs,x->Size(x)>1) then
      statR.markedJ2:=statR.markedJ2+1;
      okR(ForAll(uvs,x->x=j) and ForAll(bs,x->not x in j) and Size(gs3[1])=4,"Prop 11");
    fi;
  fi;
end;;
scanR:=function(order,ids,cap)
  local i,p,ab,q,ms,ns,m,n,d,gs,k;
  for i in ids do
    tagR:=[order,i]; p:=SmallGroup(order,i); ab:=NaturalHomomorphismByNormalSubgroup(p,DerivedSubgroup(p)); q:=Image(ab);
    if Exponent(q)<4 or Length(AbelianInvariants(q))<3 then continue; fi;
    ms:=Set(List(GQuotients(q,CyclicGroup(4)),x->PreImage(ab,Kernel(x))));
    ns:=Set(List(GQuotients(q,ElementaryAbelianGroup(4)),x->PreImage(ab,Kernel(x))));
    k:=0;
    for n in ns do
      gs:=Filtered(MaximalSubgroups(p),g->IsSubgroup(g,n));
      for m in ms do
        d:=Intersection(m,n);
        if Index(p,d)=16 then testR(p,m,n,d,gs); k:=k+1; fi;
        if k>=cap then break; fi;
      od;
      if k>=cap then break; fi;
    od;
    Print(tagR," pairs ",k,"\n");
  od;
  Print("After ",order," cumulative ",statR,"\n");
end;;
scanR(16,[1..14],32);
scanR(256,[13945,1529,13406,14764,26979],32);
scanR(128,[456,462,696,1601,1614,1615,2162],20);
scanR(64,[83,84,85,86,111,120,124,177,183,220],18);
scanR(32,[1..51],16);
QUIT;
