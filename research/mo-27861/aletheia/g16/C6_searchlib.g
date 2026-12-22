LoadPackage("autpgrp");;

BuildCyclicExt := function(A,h,z,q)
  local F,x,y,t,r,ex,ey,ez,pcgs,a,b,DecodeInv;
  F:=FreeGroup("x","y","t");;
  x:=F.1; y:=F.2; t:=F.3;
  pcgs:=Pcgs(A);
  ex:=ExponentsOfPcElement(pcgs,h(A.1));
  ey:=ExponentsOfPcElement(pcgs,h(A.2));
  ez:=ExponentsOfPcElement(pcgs,z);
  a:=LogInt(Order(A.1),2); b:=LogInt(Order(A.2),2);
  DecodeInv:=function(v) return
    x^((-Sum([1..a],i->v[i]*2^(i-1))) mod 2^a)*
    y^((-Sum([1..b],i->v[a+i]*2^(i-1))) mod 2^b); end;
  r:=F/[x^(2^a),y^(2^b),y^-1*x^-1*y*x,
        t^-1*x*t*DecodeInv(ex),t^-1*y*t*DecodeInv(ey),
        t^q*DecodeInv(ez)];
  return Image(IsomorphismPcGroup(r));
end;

BuildC2Ext := function(A,h,z) return BuildCyclicExt(A,h,z,2); end;

CocycleReps := function(A,h,q)
  local fixed,norm;
  fixed:=Subgroup(A,Filtered(Elements(A),x->h(x)=x));
  norm:=Subgroup(A,List(Elements(A),x->Product([0..q-1],i->Image(h^i,x))));
  return List(RightCosets(fixed,norm),Representative);
end;

PcAut := function(G)
  return Image(IsomorphismPcGroup(AutomorphismGroup(G)));
end;

C6Fingerprint := function(P)
  local Z,Q,U;
  Z:=Centre(P); Q:=P/Z; U:=P/DerivedSubgroup(P);
  return [Size(P),NilpotencyClassOfGroup(P),AbelianInvariants(Z),
          AbelianInvariants(Q),AbelianInvariants(U)];
end;

NoAbelianDirectFactor := function(P)
  local N;
  # At present the search reports direct-factor content rather than using a
  # potentially negative criterion; every candidate is checked by exhaustive
  # factor pairs by the caller's check.
  return fail;
end;
