SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckExt:=function(test,step)
  if not test then Print("FAIL ",step,"\n"); QUIT_GAP(1); fi;
end;;
OmegaExt:=g->Filtered(AsList(Centre(g)),x->IsOne(x^2));;
TorsExt:=g->Group(Filtered(AsList(g),x->IsOne(x^2)));;
stExt:=rec(pairs:=0,nonCE:=0,axis:=0,z:=0,zeroBeta:=0,noBetaKernel:=0,
  forcedF:=0,formula:=0,nontrivialU:=0,nontrivialH:=0,centralizer:=0);;
TestExt:=function(p,m,n,d,gs)
  local h,f,r,k,t,a,im,tn,tm,td,z,us,cs,bs,ls,ix,i,gv,u,c,b,gd,uv,vs,w,l,
      tgs,e,j,ii,iv,ys,gg,marks,uvs,outs,att;
  h:=DerivedSubgroup(m); f:=DerivedSubgroup(n); r:=ClosureGroup(h,f);
  if not IsSubgroup(Centre(m),h) or not IsSubgroup(Centre(n),f) or Exponent(r)>2 then return; fi;
  stExt.pairs:=stExt.pairs+1;
  if not IsSubgroup(Centre(p),r) then stExt.nonCE:=stExt.nonCE+1; fi;
  k:=First(MaximalSubgroups(p),g->IsSubgroup(g,m));
  CheckExt(ForAll(AsList(k),x->ForAll(GeneratorsOfGroup(k),y->(x*y)^4=x^4*y^4)),"fourth homomorphism K");
  t:=First(AsList(n),x->not x^2 in d and IsOne(x^4));
  if t=fail then return; fi;
  stExt.axis:=stExt.axis+1;
  td:=TorsExt(d); tm:=TorsExt(m); tn:=TorsExt(n);
  z:=First(OmegaExt(tm),x->not x in d);
  a:=Filtered(OmegaExt(d),x->IsOne(Comm(x,t)));
  CheckExt(IsSubset(a,AsList(f)) and Length(OmegaExt(n))=2*Length(a),"fixed involution subgroup");
  us:=List(gs,g->First(AsList(Intersection(g,m)),x->not x in d));
  bs:=List(us,u->Comm(t^2,u)); cs:=List(us,u->Comm(u,t));
  ls:=List(us,u->Set(List(a,x->Comm(x,u)))); uvs:=[]; outs:=[];
  tgs:=List(gs,TorsExt);
  for i in [1..3] do
    gv:=gs[i]; u:=us[i]; b:=bs[i]; c:=cs[i]; gd:=DerivedSubgroup(gv);
    CheckExt((Exponent(gd)<=2)=IsOne(c^2) and b=c^2*Comm(c,t) and b in r,"derived and beta");
    if not IsOne(b) then
      stExt.noBetaKernel:=stExt.noBetaKernel+1;
      CheckExt(Length(OmegaExt(tgs[i]))<=2*Length(OmegaExt(td)),"T center upper bound");
      CheckExt(Length(OmegaExt(gv))*Size(Group(Concatenation(ls[i],[b])))=2*Length(a),
        "unmarked center formula");
    fi;
    w:=First(AsList(gv),x->not x in n and IsOne(x^2)); Add(outs,w<>fail);
    if w<>fail and IsOne(b) then
      CheckExt(ForAny(AsList(Intersection(gv,m)),x->not x in d and IsOne(x^2)),"zero beta location");
    fi;
    if not IsSubgroup(Centre(p),f) then continue; fi;
    uv:=Group(Concatenation([One(p)],List(AsList(d),x->Comm(c,x)))); Add(uvs,uv);
    CheckExt(IsSubgroup(Intersection(h,f),uv) and ForAll(AsList(d),x->Comm(c,x)=Comm(Comm(x,u),t)),
      "mixed commutator formula");
    if not IsTrivial(uv) then stExt.nontrivialU:=stExt.nontrivialU+1; fi;
    if w<>fail and IsOne(c^2) then
      stExt.formula:=stExt.formula+1;
      if not IsSubgroup(Centre(p),h) then stExt.nontrivialH:=stExt.nontrivialH+1; fi;
      CheckExt(CommutatorSubgroup(gd,gv)=ClosureGroup(uv,b),"third term");
      if not IsOne(b) and IsTrivial(uv) then
        stExt.centralizer:=stExt.centralizer+1;
        CheckExt(Centralizer(gv,gd)=Intersection(gv,k),"characteristic even subgroup");
      fi;
    fi;
  od;
  if IsSubgroup(Centre(p),f) then
    CheckExt(ForAll(AsList(d),x->Comm(cs[1],x)*Comm(cs[2],x)=Comm(cs[3],x)),"U additivity");
  fi;
  if z<>fail then
    stExt.z:=stExt.z+1;
    j:=PositionProperty(gs,g->z in g);
    CheckExt(IsOne(cs[j]^2) and ls[j]=[One(p)] and Length(Set(ls{Difference([1..3],[j])}))=1,
      "z and two equal actions");
    if IsOne(bs[j]) and Index(tm,td)=2 then
      stExt.zeroBeta:=stExt.zeroBeta+1;
      CheckExt(Length(OmegaExt(tgs[j]))=4*Length(OmegaExt(td)),"zero beta center lower bound");
    fi;
    if ForAll(bs,x->not IsOne(x)) and Length(Set(List(gs,g->Length(OmegaExt(g)))))=1 then
      stExt.forcedF:=stExt.forcedF+1;
      CheckExt(Length(Set(bs))=3 and ForAll(ls,l->Length(l)=1) and IsSubgroup(Centre(p),f),
        "forced F");
    fi;
  fi;
end;;
ControlExt:=function()
  local free,g,tt,u,w,c,b,h,f,p,pc,d,m,n,gs;
  free:=FreeGroup(7); g:=GeneratorsOfGroup(free);
  tt:=g[1]; u:=g[2]; w:=g[3]; c:=g[4]; b:=g[5]; h:=g[6]; f:=g[7];
  p:=free/[tt^4,u^2,w^2,c^2,b^2,h^2,f^2,Comm(u,tt)*c,Comm(w,tt),Comm(c,tt),Comm(b,tt),
    Comm(h,tt)*f,Comm(f,tt),Comm(w,u),Comm(c,u),Comm(b,u)*h,Comm(h,u),Comm(f,u),
    Comm(c,w),Comm(b,w),Comm(h,w),Comm(f,w),Comm(b,c)*f,Comm(h,c),Comm(f,c),
    Comm(h,b),Comm(f,b),Comm(f,h)];
  pc:=IsomorphismPcGroup(p); g:=List(GeneratorsOfGroup(p),x->Image(pc,x)); p:=Image(pc);
  d:=Group(g{[4..7]}); m:=Group(g{[2..7]}); n:=Group(g{[1,4,5,6,7]});
  gs:=List([g[2],g[3],g[2]*g[3]],x->ClosureGroup(n,x));
  CheckExt(Size(p)=256 and Size(d)=16 and Intersection(m,n)=d and IsNormal(p,m) and IsNormal(p,n)
    and AbelianInvariants(p/m)=[4] and AbelianInvariants(p/n)=[2,2],"constructed axes");
  TestExt(p,m,n,d,gs);
  Print("Constructed P ",IdGroup(p)," kernels ",List([m,n],IdGroup)," stats ",stExt,"\n");
end;;
ControlExt();
ScanExt:=function(order,ids,cap)
  local i,p,ab,a,ms,ns,m,n,d,j,gs;
  for i in ids do
    if Runtime()>130000 then Print("Guard before ",[order,i]," ",stExt,"\n"); QUIT_GAP(0); fi;
    p:=SmallGroup(order,i); ab:=NaturalHomomorphismByNormalSubgroup(p,DerivedSubgroup(p)); a:=Image(ab);
    if Exponent(a)<4 or Length(AbelianInvariants(a))<3 then continue; fi;
    ms:=Set(List(GQuotients(a,CyclicGroup(4)),x->PreImage(ab,Kernel(x))));
    ns:=Set(List(GQuotients(a,ElementaryAbelianGroup(4)),x->PreImage(ab,Kernel(x))));
    j:=0;
    for n in ns do
      gs:=Filtered(MaximalSubgroups(p),x->IsSubgroup(x,n));
      for m in ms do
        d:=Intersection(m,n);
        if Index(p,d)=16 then TestExt(p,m,n,d,gs); j:=j+1; fi;
        if j>=cap then break; fi;
      od;
      if j>=cap then break; fi;
    od;
    Print([order,i]," tested ",j," pairs\n");
  od;
end;;
ScanExt(256,[1529,14764,13406,26979],32);
ScanExt(128,[456,462,696,1614,1615,2162],24);
ScanExt(64,[83,84,85,86,111],16);
ScanExt(32,[1..51],8);
ScanExt(16,[1..14],8);
Print("Cumulative ",stExt,"\n");
QUIT;
