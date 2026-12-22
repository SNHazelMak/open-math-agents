SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Chk:=function(test,step) if not test then Print("FAIL ",step,"\n"); fi; end;;
st:=rec(pairs:=0,Fcentral:=0,badd:=0,binj:=0,J2:=0,J2ok:=0,g3:=0);;
T2:=function(p,m,n,d,gs)
  local h,f,r,j,t,s,us,bs,i,u,gv,cs,ws,uvs,e,x,lifts,g3;
  h:=DerivedSubgroup(m); f:=DerivedSubgroup(n); r:=ClosureGroup(h,f);
  if not IsSubgroup(Centre(m),h) or not IsSubgroup(Centre(n),f) or Exponent(r)>2 then return; fi;
  st.pairs:=st.pairs+1;
  if not IsSubgroup(Centre(p),f) then return; fi;
  t:=First(AsList(n),x->not x^2 in d and IsOne(x^4)); if t=fail then return; fi;
  st.Fcentral:=st.Fcentral+1; s:=t^2; j:=Intersection(h,f);
  # lifts in M over each line, ordered so that us[3] is over v1+v2
  us:=List(gs,g->First(AsList(Intersection(g,m)),x->not x in d));
  bs:=List(us,u->Comm(s,u));
  # b additive: product of b over the two lines = b over third line
  Chk(bs[1]*bs[2]=bs[3],"b additive"); st.badd:=st.badd+1;
  # b lift independence
  Chk(ForAll([1..3],i->ForAll(AsList(d),y->Comm(s,us[i]*y)=bs[i])),"b lift independent");
  if ForAll(bs,b->not IsOne(b)) then st.binj:=st.binj+1; fi;
  # U_v via [[d,u],t]
  uvs:=List(us,u->Group(Concatenation([One(p)],List(AsList(d),y->Comm(Comm(y,u),t)))));
  # gamma3 formula using an involution lift when it exists
  for i in [1..3] do
    gv:=gs[i]; x:=First(AsList(gv),y->not y in n and IsOne(y^2));
    if x<>fail and ForAll(bs,b->not IsOne(b)) then
      g3:=CommutatorSubgroup(DerivedSubgroup(gv),gv);
      Chk(g3=ClosureGroup(uvs[i],bs[i]),"gamma3"); st.g3:=st.g3+1;
    fi;
  od;
  if Size(j)=2 and ForAll(bs,b->not IsOne(b)) and Length(Set(List(gs,g->Size(CommutatorSubgroup(DerivedSubgroup(g),g)))))=1 and ForAny(uvs,U->not IsTrivial(U)) then
    st.J2:=st.J2+1;
    Chk(ForAll(uvs,U->U=j) and ForAll(bs,b->not b in j),"J2 dichotomy"); st.J2ok:=st.J2ok+1;
  fi;
end;;
Ctrl:=function()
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
  T2(p,m,n,d,gs); Print("control ",st,"\n");
end;;
Ctrl();
Scan:=function(order,ids,cap)
  local i,p,ab,a,ms,ns,m,n,d,jj,gs,us,lines;
  for i in ids do
    if Runtime()>240000 then Print("Guard before ",[order,i]," ",st,"\n"); return; fi;
    p:=SmallGroup(order,i); ab:=NaturalHomomorphismByNormalSubgroup(p,DerivedSubgroup(p)); a:=Image(ab);
    if Exponent(a)<4 or Length(AbelianInvariants(a))<3 then continue; fi;
    ms:=Set(List(GQuotients(a,CyclicGroup(4)),x->PreImage(ab,Kernel(x))));
    ns:=Set(List(GQuotients(a,ElementaryAbelianGroup(4)),x->PreImage(ab,Kernel(x))));
    jj:=0;
    for n in ns do
      for m in ms do
        d:=Intersection(m,n);
        if Index(p,d)=16 then
          # order the three G_v so that third is the product line
          us:=Filtered(AsList(m),x->not x in d);
          gs:=Set(List(us,x->ClosureGroup(n,x)));
          lines:=[gs[1],gs[2]];
          Add(lines,First(gs,g->not g in lines));
          T2(p,m,n,d,lines); jj:=jj+1;
        fi;
        if jj>=cap then break; fi;
      od;
      if jj>=cap then break; fi;
    od;
  od;
end;;
Scan(64,[1..267],12);
Print("after 64 ",st,"\n");
Scan(128,[1..2328],6);
Print("Cumulative ",st,"\n");
QUIT;
