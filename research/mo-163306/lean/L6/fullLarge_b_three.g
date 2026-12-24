SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
ThreeB:=function()
  local V,R,Z,vs,v,zeta,chi,psi,tags,rk,k,c;
  V:=GF(2)^2; R:=GF(2)^3;
  vs:=Filtered(AsList(V),x->not IsZero(x));
  Z:=List(vs,v->Concatenation(v,[Zero(GF(2))]));
  c:=[0,0];
  for zeta in Filtered(AsList(R),x->not IsZero(x)) do
    for chi in AsList(V) do for psi in AsList(V) do
      if IsZero(chi) and IsZero(psi) then continue; fi;
      tags:=List(vs,v->not IsZero(chi*v) or not IsZero(psi*v));
      rk:=List([1..3],k->Position([false,true],tags[k] and not Z[k]=zeta));
      c[1]:=c[1]+1;
      if Size(Set(rk))=1 then
        c[2]:=c[2]+1;
        Assert(0,not zeta in Z and RankMat([chi,psi])=2);
      fi;
    od; od;
  od;
  Print("rank profiles [tested,constant] ",c,"\n");
end;;
QuotThreeB:=function()
  local Q,g,t,f,b,d,s,P,Y,F,h,r;
  Q:=AbelianGroup(IsPcGroup,[4,2,2]);
  g:=IndependentGeneratorsOfAbelianGroup(Q);
  t:=First(g,x->Order(x)=4); f:=Filtered(g,x->Order(x)=2);
  r:=[];
  for d in [One(Q),t^2,f[1],f[1]*f[2]] do
    if d=One(Q) then
      P:=DirectProduct(CyclicGroup(2),Q);
      b:=Image(Embedding(P,1),GeneratorsOfGroup(Source(Embedding(P,1)))[1]);
    else
      s:=GroupHomomorphismByImages(Q,Q,Concatenation([t],f),Concatenation([t*d],f));
      P:=SemidirectProduct(Group(s),Q);
      b:=Image(Embedding(P,1),s);
    fi;
    h:=Embedding(P,2);
    Y:=Subgroup(P,Concatenation([b,Image(h,t^2)],List(f,x->Image(h,x))));
    F:=Filtered(AsList(P),x->Order(x)<=2);
    Add(r,[Size(DerivedSubgroup(P)),Size(FrattiniSubgroup(P)),Length(F)]);
    Assert(0,(d=t^2)=(Length(F)<>Size(Y)));
    Assert(0,ForAll(AsList(Y),x->x in F));
  od;
  Print("quotient [derived,Frattini,involutions incl. identity] ",r,"\n");
end;;
ThreeB();
QuotThreeB();
CrossThreeB:=function()
  local V,a,b,z,s,m,ev,evY,tags,h,x,p1,p2,k,e,w,sg,S,aa,bb,n;
  V:=GF(2)^2;
  ev:=[ [1,0],[0,1],[1,1] ]*One(GF(2));
  S:=GF(2)^3;
  n:=[0,0];
  for p1 in AsList(S) do for p2 in AsList(S) do
    for s in AsList(V) do for a in AsList(V) do for b in AsList(V) do
      k:=true;
      for h in ev do for x in ev do
        w:=x[1]*a+x[2]*b;
        if (h*w)*[1,0,0]*One(GF(2))<>(h*x)*p1+(h*s)*Concatenation([Zero(GF(2))],x) then k:=false; fi;
      od; od;
      if not k then continue; fi;
      n[1]:=n[1]+1;
      Assert(0,IsZero(s) and IsZero(p1{[2,3]}) and a=p1[1]*ev[1] and b=p1[1]*ev[2]);
      for sg in GF(2) do
        for x in ev do
          w:=x[1]*a+x[2]*b;
          z:=Concatenation([Zero(GF(2))],x);
          aa:=p2[1]*x[1]+p2[2]*x[2];
          bb:=aa*[1,0,0]*One(GF(2))+(sg+p1[1])*z;
          Assert(0,aa*p1+p1[1]*bb=p1[1]*(sg+p1[1])*z);
          n[2]:=n[2]+1;
        od;
      od;
    od; od; od;
  od; od;
  Print("cross products [compatible data, final scalar identities] ",n,"\n");
end;;
CrossThreeB();
QUIT;
