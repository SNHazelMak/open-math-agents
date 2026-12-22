SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
NowCE := function()
  if IsBoundGlobal("NanosecondsSinceEpoch") then
    return QuoInt(CallFuncList(ValueGlobal("NanosecondsSinceEpoch"),[]),1000000);
  fi;
  return Runtime();
end;;
StartCE:=NowCE();;
tagCE:=[];;
countsCE:=rec(markings:=0,axis:=0,centralLift:=0,centralLiftNontrivialBeta:=0,
  lines:=0,nontrivialQ:=0,outside:=0,centralizer:=0,centerFormula:=0,
  nontrivialL:=0,injective:=0,matchedX:=0,forcedM:=0,unequalKernels:=0);;
GuardCE:=function()
  if NowCE()-StartCE>230000 then
    Print("Guard reached at ",tagCE,"; cumulative ",countsCE,"\n"); QUIT_GAP(0);
  fi;
end;;
MustCE:=function(ok,label)
  if not ok then Print("FAIL ",tagCE," ",label,"\n"); QUIT_GAP(1); fi;
end;;
OmegaCE:=g->Filtered(AsList(Centre(g)),x->IsOne(x^2));;
CheckCE:=function(p,m,n,d,gs)
  local r,t,tt,im,inn,tm,td,tn,a,z,cs,us,bs,ls,qs,xs,i,j,g,u,q,c,b,w,gd,x,k,
      v,e,witness,odd,oc,cm,cn,img,iv,ord,nz,central,marks;
  GuardCE(); countsCE.markings:=countsCE.markings+1;
  r:=ClosureGroup(DerivedSubgroup(m),DerivedSubgroup(n));
  if not IsSubgroup(Centre(p),r) or Exponent(r)>2 then return; fi;
  t:=First(AsList(n),x->IsOne(x^4) and not x^2 in d);
  if t=fail then return; fi;
  countsCE.axis:=countsCE.axis+1;
  tt:=t^2; im:=Filtered(AsList(m),x->IsOne(x^2)); inn:=Filtered(AsList(n),x->IsOne(x^2));
  tm:=Group(im); td:=Group(Filtered(AsList(d),x->IsOne(x^2))); tn:=Group(inn);
  MustCE(tn=ClosureGroup(td,tt) and Size(tn)=2*Size(td),"axis torsion");
  a:=OmegaCE(d); cm:=OmegaCE(m); cn:=OmegaCE(n);
  MustCE(Length(cn)*Length(Set(List(a,x->Comm(x,t))))=2*Length(a),"N center count");
  z:=First(OmegaCE(tm),x->not x in d);
  if Size(tm)=Size(tn) and Length(OmegaCE(tm))=Length(OmegaCE(tn)) then
    MustCE(z<>fail and Intersection(tm,d)=td,"central outside lift");
  fi;
  if z<>fail then
    countsCE.centralLift:=countsCE.centralLift+1;
    MustCE(IsOne(Comm(z,t)^2) and ForAll(a,x->IsOne(Comm(x,z))),"central lift square");
    if not IsOne(Comm(tt,z)) then countsCE.centralLiftNontrivialBeta:=countsCE.centralLiftNontrivialBeta+1; fi;
  fi;
  us:=List(gs,g->First(AsList(Intersection(m,g)),x->not x in d));
  bs:=List(us,u->Comm(tt,u)); cs:=List(us,u->Comm(u,t)); qs:=List(cs,c->c^2);
  ls:=List(us,u->Set(List(a,x->Comm(x,u)))); xs:=[]; marks:=[];
  MustCE(bs[1]*bs[2]=bs[3],"beta linearity");
  MustCE(ForAll(a,x->Comm(x,us[1])*Comm(x,us[2])=Comm(x,us[3])),"central involution action");
  for i in [1..3] do
    countsCE.lines:=countsCE.lines+1;
    g:=gs[i]; c:=cs[i]; b:=bs[i]; q:=qs[i]; u:=us[i]; gd:=DerivedSubgroup(g);
    MustCE(c in Centre(d) and b=q*Comm(c,t) and Exponent(gd)<=4
      and (Exponent(gd)<=2)=IsOne(q),"derived exponent and D centralizer");
    if not IsOne(q) then countsCE.nontrivialQ:=countsCE.nontrivialQ+1; fi;
    if Length(ls[i])>1 then countsCE.nontrivialL:=countsCE.nontrivialL+1; fi;
    w:=First(AsList(g),x->not x in n and IsOne(x^2));
    if w<>fail then
      countsCE.outside:=countsCE.outside+1;
      MustCE(Comm(c,u)=q and CommutatorSubgroup(gd,g)=Group(q,b),"outside diagonal");
    fi;
    x:=Group(Concatenation(GeneratorsOfGroup(d),[tt,u])); Add(xs,x);
    if IsOne(q) and not IsOne(b) and w<>fail then
      countsCE.centralizer:=countsCE.centralizer+1;
      MustCE(x=Centralizer(g,gd),"characteristic even subgroup");
    fi;
    if not IsOne(b) then
      countsCE.centerFormula:=countsCE.centerFormula+1;
      MustCE(Length(OmegaCE(x))*Size(Group(Concatenation(ls[i],[b])))=2*Length(a),
        "line center count");
    fi;
    if z<>fail and z in g then
      MustCE(ls[i]=[One(p)] and IsOne(q),"distinguished line");
      Add(marks,i);
    fi;
  od;
  if z<>fail then
    MustCE(Length(marks)=1 and Length(Set(ls{Difference([1..3],marks)}))=1,"two equal actions");
  fi;
  if ForAll(bs,b->not IsOne(b)) and ForAll(qs,IsOne) then
    countsCE.injective:=countsCE.injective+1;
    MustCE(ForAll(cs,c->c in a) and 2*Length(cn)<=Length(a),"N bound");
    if Length(Set(List(xs,x->Length(OmegaCE(x)))))=1 then
      countsCE.matchedX:=countsCE.matchedX+1;
      if z<>fail then
        countsCE.forcedM:=countsCE.forcedM+1;
        MustCE(ForAll(ls,l->Length(l)=1) and IsSubset(cm,a) and Length(cm)>Length(cn),
          "M bound and contradiction");
        if IdGroup(m)<>IdGroup(n) then countsCE.unequalKernels:=countsCE.unequalKernels+1; fi;
      fi;
    fi;
  fi;
end;;
ScanCE:=function(order,ids,cap)
  local i,p,proj,ab,ms,ns,m,n,d,gs,j;
  for i in ids do
    tagCE:=[order,i]; GuardCE();
    p:=SmallGroup(order,i);
    proj:=NaturalHomomorphismByNormalSubgroup(p,DerivedSubgroup(p)); ab:=Image(proj);
    if Exponent(ab)<4 or Length(AbelianInvariants(ab))<3 then continue; fi;
    ms:=Set(List(GQuotients(ab,CyclicGroup(4)),f->PreImage(proj,Kernel(f))));
    ns:=Set(List(GQuotients(ab,ElementaryAbelianGroup(4)),f->PreImage(proj,Kernel(f))));
    j:=0;
    for n in ns do
      gs:=Filtered(MaximalSubgroups(p),g->IsSubgroup(g,n));
      for m in ms do
        d:=Intersection(m,n);
        if Index(p,d)=16 then
          CheckCE(p,m,n,d,gs); j:=j+1;
          if j>=cap then break; fi;
        fi;
      od;
      if j>=cap then break; fi;
    od;
    if order>64 then Print(tagCE,": ",j," pairs\n"); fi;
  od;
  Print("Completed ",order," on ",Length(ids)," IDs, cumulative ",countsCE,"\n");
end;;
ScanCE(16,[1..NrSmallGroups(16)],100000);
ScanCE(32,[1..NrSmallGroups(32)],100000);
ScanCE(256,[1529,13406,14764,26979],32);
ScanCE(128,[456,462,696,1614,1615,2162],40);
ScanCE(64,[1..NrSmallGroups(64)],100000);
QUIT;
