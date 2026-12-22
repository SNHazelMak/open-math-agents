SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
MustR:=function(x,msg) if not x then Print("FAILED ",msg,"\n"); QUIT_GAP(1); fi; end;;
br:=g->Filtered(AsList(Centre(g)),x->IsOne(x^2));;
tr:=g->Group(Filtered(AsList(g),x->IsOne(x^2)));;
Cr:=function(a,g) return Group(Concatenation([One(g)],List(GeneratorsOfGroup(g),x->Comm(a,x)))); end;;
LinesR:=g->List(Filtered(AsList(g),x->not IsOne(x)),x->Group(x));;
MassR:=function(g)
  local l,el,vals;
  el:=List(br(tr(g)),x->Cr(x,g));
  vals:=List(LinesR(DerivedSubgroup(g)),l->Number(el,c->IsSubgroup(l,c)));
  return [Sum(vals),SortedList(vals)];
end;;
ControlR:=function(mode)
  local fr,c,f,p,q,d,m,n,u,w,t,s,j,h,ff,k,gs,us,bs,cs,uvs,td,tm,tn,aa,az,a0,dk,
        gv,gd,g3,ev,ctr,b,i,w0,det,el,l,extra,xx,pin,dm,im,vm,vo,ph;
  # t,z,w,s,d1,d2,c1,c2,h1,h2,j,b1,b2,q1,q2,e. Remove unused generators by taking a subgroup.
  fr:=FreeGroup(16); f:=GeneratorsOfGroup(fr); c:=SingleCollector(fr,List([1..16],x->2));
  SetPower(c,1,f[4]); SetPower(c,3,f[13]); SetPower(c,5,f[14]); SetPower(c,6,f[15]);
  SetConjugate(c,2,1,f[2]*f[7]); SetConjugate(c,3,1,f[3]*f[8]);
  SetConjugate(c,4,2,f[4]*f[12]); SetConjugate(c,4,3,f[4]*f[13]);
  SetConjugate(c,7,1,f[7]*f[12]); SetConjugate(c,8,1,f[8]*f[13]);
  SetConjugate(c,5,2,f[5]*f[9]);
  if mode=1 then
    SetConjugate(c,5,3,f[5]*f[10]);
    SetConjugate(c,7,5,f[7]*f[12]); SetConjugate(c,8,5,f[8]*f[13]);
    SetConjugate(c,9,1,f[9]*f[12]); SetConjugate(c,10,1,f[10]*f[13]);
  else
    SetConjugate(c,6,3,f[6]*f[9]);
    SetConjugate(c,7,5,f[7]*f[11]); SetConjugate(c,8,6,f[8]*f[11]);
    SetConjugate(c,9,1,f[9]*f[11]);
  fi;
  if mode<>3 then SetConjugate(c,3,2,f[3]*f[12]); fi;
  UpdatePolycyclicCollector(c);
  q:=GroupByRws(c); f:=GeneratorsOfGroup(q); t:=f[1]; u:=f[2]; w:=f[3]; s:=t^2;
  if mode=1 then dk:=[5,7,8,9,10,12,13,14];
  else dk:=[5,6,7,8,9,11,12,13,14,15]; fi;
  d:=Group(f{dk});
  if mode=3 then
    # A central C4 with square b1 permits the third involution lift without [z,w]=b1.
    extra:=CyclicGroup(4); q:=DirectProduct(q,extra); im:=Embedding(q,1);
    t:=Image(im,t); u:=Image(im,u); w:=Image(im,w); s:=t^2;
    d:=Image(im,d); xx:=Image(Embedding(q,2),GeneratorsOfGroup(extra)[1]);
    pin:=NaturalHomomorphismByNormalSubgroup(q,Group(xx^2*Image(im,f[12])));
    t:=Image(pin,t); u:=Image(pin,u); w:=Image(pin,w); s:=t^2;
    d:=ClosureGroup(Image(pin,d),Image(pin,xx)); extra:=Image(pin,xx);
  fi;
  m:=ClosureGroup(ClosureGroup(d,u),w); n:=ClosureGroup(d,t); p:=ClosureGroup(m,t); k:=ClosureGroup(m,s);
  h:=DerivedSubgroup(m); ff:=DerivedSubgroup(n); j:=Intersection(h,ff);
  MustR(Intersection(m,n)=d and Index(p,d)=16 and IsNormal(p,m) and IsNormal(p,n) and
     AbelianInvariants(p/m)=[4] and AbelianInvariants(p/n)=[2,2] and IsSubgroup(Centre(m),h) and
     IsSubgroup(Centre(p),ff) and Exponent(ClosureGroup(h,ff))=2,"control setup");
  us:=[u,w,u*w]; if mode=3 then us[3]:=us[3]*extra; fi;
  bs:=List(us,x->Comm(s,x)); cs:=List(us,x->Comm(x,t)); gs:=List(us,x->ClosureGroup(n,x));
  uvs:=List(cs,x->Cr(x,d)); td:=tr(d); tm:=tr(m); tn:=tr(n); aa:=br(d); az:=br(td);
  a0:=Filtered(aa,a->IsOne(Comm(a,t))); l:=ClosureGroup(d,s);
  MustR(Size(Group(bs))=4 and bs[1]*bs[2]=bs[3] and IsOne(u^2) and
    ForAll([2,3],i->IsOne((s*us[i])^2)) and ForAll(cs,x->x in az),"axes and c in B(T(D))");
  MustR(tm=ClosureGroup(td,u) and u in br(tm) and tn=ClosureGroup(td,s) and
    Size(tm)=2*Size(td) and Size(tn)=Size(tm),"torsion products");
  MustR(ForAll(AsList(d),a->Comm(cs[1],a)*Comm(cs[2],a)=Comm(cs[3],a)),"mu additive");
  for i in [1..3] do
    gv:=gs[i]; gd:=DerivedSubgroup(gv); g3:=CommutatorSubgroup(gd,gv); ev:=Intersection(k,gv);
    ctr:=Centralizer(gv,gd); b:=bs[i];
    MustR(g3=ClosureGroup(uvs[i],b) and ctr=ClosureGroup(ClosureGroup(Centralizer(d,cs[i]),s),us[i]),"third and centralizer");
    MustR(IsSubgroup(ctr,tr(gv)),"derived centralizes torsion");
    if mode=1 then
      MustR(Size(g3)=2 and uvs[i]=Group(b) and Centralizer(d,cs[i])=Centralizer(d,cs[1]),"common kernel");
      MustR(Length(br(ctr))*Size(Group(Concatenation([b],List(br(Centralizer(d,cs[i])),a->Comm(a,us[i])))))=
       2*Length(br(Centralizer(d,cs[i]))),"centralizer count");
    else
      w0:=ClosureGroup(ff,CommutatorSubgroup(d,Group(us[i])));
      MustR(Size(g3)=4 and Set(Filtered(AsList(gd),a->Index(gv,Centralizer(gv,a))<=2))=Set(AsList(w0))
        and Centralizer(gv,w0)=ev and CommutatorSubgroup(w0,gv)=uvs[i],"intrinsic even and j");
      ph:=FrattiniSubgroup(gv);
      det:=Filtered(AsList(ph),a->Size(Cr(a,ev))=2 and Cr(a,ev)<>uvs[i]);
      MustR(s in det and ForAll(det,a->Cr(a,ev)=Group(b) and Centralizer(ev,a)=l),"intrinsic b and L");
      if i<>1 then
        el:=Filtered(AsList(ev),a->not a in l and IsOne(a^2));
        MustR(ForAll(el,x->not x in m and ForAll(az,a->Comm(a,x)<>b)),"outside transport");
      fi;
    fi;
  od;
  if mode=1 then
    MustR(Length(aa)>=4*Length(a0) and Length(br(m))>Length(br(n)),"small gamma obstruction");
  else
    MustR(Length(aa)=2*Length(a0) and ForAll(az,a->Cr(a,m)=Cr(a,d)),"D and M comparison");
    if mode=3 then MustR(Size(j)=2 and ForAll(uvs,v->v=j) and ForAll(bs,b0->not b0 in j),"Prop 11"); fi;
    dm:=List(az,a->Cr(a,d));
    for l in LinesR(ff) do
      vm:=Number(dm,x->IsSubgroup(l,x)); vo:=Number(br(tn),a->IsSubgroup(l,Cr(a,n)));
      MustR(vo<=vm and (l<>uvs[1] or 2*vo<=vm),"line deficit");
    od;
  fi;
  Print("Control ",mode," order ",Size(p)," sizes H,F,J,B(M),B(N),U,gamma3 ",
     [Size(h),Size(ff),Size(j),Length(br(m)),Length(br(n)),Size(uvs[1]),Size(g3)]," masses M,N ",[MassR(m),MassR(n)],"\n");
end;;
FormalR:=function()
  local f,v,j,a,b,r,q,bs,mus,dims,cnt,good,i;
  f:=ElementaryAbelianGroup(8); v:=ElementaryAbelianGroup(4);
  cnt:=0; good:=0;
  for j in LinesR(f) do
    for a in Filtered(AsList(f),x->not IsOne(x)) do
      for b in Filtered(AsList(f),x->not IsOne(x) and x<>a) do
        bs:=[a,b,a*b];
        for r in AsList(v) do for q in AsList(v) do
          if IsOne(r) and IsOne(q) then continue; fi;
          mus:=[r,q,r*q]; cnt:=cnt+1;
          dims:=[];
          for i in [1..3] do
            if IsOne(mus[i]) then Add(dims,2); else Add(dims,Size(ClosureGroup(j,bs[i]))); fi;
          od;
          if Length(Set(dims))=1 then
            good:=good+1;
            MustR(ForAll(mus,x->not IsOne(x)) and ForAll(bs,x->not x in j) and dims[1]=4,"formal Prop 11");
          fi;
        od; od;
      od;
    od;
  od;
  Print("Formal Prop 11 tuples ",cnt," equal third sizes ",good,"\n");
end;;
FormalR();
ControlR(1);
ControlR(2);
ControlR(3);
SmallR:=function()
  local id,p,ab,q,ns,ms,m,n,d,az,aa,td,tn,tm,h,f,j,t,s,z,l,vm,vo,ct,ds,bm,
        em,gs,i,us,cs,uvs,bs,ux,gd,ctr,gg,dd,cm,allm;
  ct:=rec(pairs:=0,axes:=0,matched:=0,linesN:=0,linesM:=0,torsion:=0,centralizer:=0);
  for id in [[16,10],[32,26],[64,111],[128,696],[128,1614],[256,13945],[256,1529],[256,13406]] do
    p:=SmallGroup(id[1],id[2]); ab:=NaturalHomomorphismByNormalSubgroup(p,DerivedSubgroup(p)); q:=Image(ab);
    ms:=Set(List(GQuotients(q,CyclicGroup(4)),x->PreImage(ab,Kernel(x))));
    ns:=Set(List(GQuotients(q,ElementaryAbelianGroup(4)),x->PreImage(ab,Kernel(x))));
    i:=0;
    for n in ns do
      for m in ms do
        d:=Intersection(m,n);
        if Index(p,d)<>16 then continue; fi;
        i:=i+1; if i>20 then break; fi;
        ct.pairs:=ct.pairs+1;
        h:=DerivedSubgroup(m); f:=DerivedSubgroup(n);
        if Exponent(ClosureGroup(h,f))>2 or not IsSubgroup(Centre(m),h) or not IsSubgroup(Centre(p),f) then continue; fi;
        if IdGroup(m)=IdGroup(n) then
          ct.matched:=ct.matched+1; MustR(MassR(m)=MassR(n),"line statistic invariant");
        fi;
        t:=First(AsList(n),x->not x^2 in d and IsOne(x^4)); if t=fail then continue; fi;
        ct.axes:=ct.axes+1; s:=t^2;
        td:=tr(d); tm:=tr(m); tn:=tr(n); az:=br(td); aa:=br(d);
        for l in LinesR(f) do
          em:=Filtered(az,a->IsSubgroup(l,Cr(a,d)));
          vm:=Number(br(tn),a->IsSubgroup(l,Cr(a,n)));
          MustR(vm=2*Number(em,a->Comm(a,t) in l),"N line formula");
          ct.linesN:=ct.linesN+1;
        od;
        if IsSubset(br(tm),az) and ForAll(az,a->Cr(a,m)=Cr(a,d)) then
          for l in LinesR(h) do
            MustR(Number(br(tm),a->IsSubgroup(l,Cr(a,m)))>=Number(az,a->IsSubgroup(l,Cr(a,d))),"M line lower bound");
            ct.linesM:=ct.linesM+1;
          od;
        fi;
        gs:=Filtered(MaximalSubgroups(p),g->IsSubgroup(g,n));
        for gg in gs do
          ux:=First(AsList(Intersection(gg,m)),a->not a in d);
          gd:=DerivedSubgroup(gg); ctr:=Centralizer(gg,gd);
          if ux in br(tm) or ForAny(br(tm),a->a in gg and not a in d) then
            ct.torsion:=ct.torsion+1;
            MustR(IsSubgroup(ctr,tr(gg)),"distinguished torsion centralizes derived");
          fi;
          ux:=First(AsList(gg),a->not a in n and IsOne(a^2)); if ux=fail then continue; fi;
          if not ux in m then ux:=s*ux; fi;
          if not IsOne(Comm(ux,t)^2) then continue; fi;
          dd:=Centralizer(d,Comm(ux,t));
          if dd<>d then
            ct.centralizer:=ct.centralizer+1;
            MustR(ctr=ClosureGroup(ClosureGroup(dd,s),ux),"mixed centralizer formula");
          fi;
        od;
      od;
      if i>=20 then break; fi;
    od;
  od;
  Print("Additional small checks ",ct,"\n");
end;;
SmallR();
Print("Finished controls\n");
QUIT;
