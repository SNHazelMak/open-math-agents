LoadPackage("autpgrp");;
BuildExt := function(A,h,z)
  local F,x,y,t,r,s,hx,hy,ex,ey,ez,pcgs,a,b,wx,wy,wz,Decode,DecodeInv;
  F:=FreeGroup("x","y","t");;
  x:=F.1; y:=F.2; t:=F.3;
  hx:=h(A.1); hy:=h(A.2);
  pcgs:=Pcgs(A);
  ex:=ExponentsOfPcElement(pcgs,hx);
  ey:=ExponentsOfPcElement(pcgs,hy);
  ez:=ExponentsOfPcElement(pcgs,z);
  a:=LogInt(Order(A.1),2); b:=LogInt(Order(A.2),2);
  Decode:=function(v) return x^Sum([1..a],i->v[i]*2^(i-1))*
                            y^Sum([1..b],i->v[a+i]*2^(i-1)); end;
  DecodeInv:=function(v) return
    x^((-Sum([1..a],i->v[i]*2^(i-1))) mod 2^a)*
    y^((-Sum([1..b],i->v[a+i]*2^(i-1))) mod 2^b); end;
  r:=F/[x^(2^a),y^(2^b),y^-1*x^-1*y*x,
                 t^-1*x*t*DecodeInv(ex),
                 t^-1*y*t*DecodeInv(ey),
                 t^2*DecodeInv(ez)];
  return Image(IsomorphismPcGroup(r));
end;
A:=AbelianGroup(IsPcGroup,[128,2]);;
U:=AutomorphismGroup(A);;
h:=First(ConjugacyClasses(U),c->Order(Representative(c))=2 and not IsOne(Representative(c)));;
Print("h=",Representative(h),"\n");;
P:=BuildExt(A,Representative(h),One(A));;
Print("size=",Size(P)," pc=",IsPcGroup(P)," id=",IdGroup(P),"\n");
QUIT;
