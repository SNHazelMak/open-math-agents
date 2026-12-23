PofN := function(N)
  local F,a,b,z,G,iso,P;
  F:=FreeGroup("a","b","z");; a:=F.1; b:=F.2; z:=F.3;
  G:=F/[a^(2*N),b^2,z^N,Comm(a,z),Comm(b,z),
        z^2*a^(-N-4),b*a*b*a*z^(-N/2-1)];
  iso:=IsomorphismPcGroup(G); P:=Image(iso);
  return [P,Image(iso,G.1),Image(iso,G.2),Image(iso,G.3)];
end;;
C4ofM := function(m)
  local F,a,b,t,n,q,G,iso,P;
  F:=FreeGroup("a","b","t");; a:=F.1; b:=F.2; t:=F.3;
  n:=2^m; q:=n/4;
  G:=F/[a^n,b^2,t^2,Comm(a,b),
        t^-1*a*t*a^(-q-1)*b^-1,
        t^-1*b*t*b^-1*a^(-2*q)];
  iso:=IsomorphismPcGroup(G); P:=Image(iso);
  return [P,Image(iso,G.1),Image(iso,G.2),Image(iso,G.3)];
end;;
for m in [4..6] do
  N:=2^(m-1); L:=PofN(N); P:=L[1]; K:=C4ofM(m); Q:=K[1];
  iso:=IsomorphismGroups(P,Q); pcs:=SpecialPcgs(Q);
  WordInC4 := function(x,K,N)
    local i,e,f;
    for i in [0..4*N-1] do for e in [0,1] do for f in [0,1] do
      if x=K[2]^i*K[3]^e*K[4]^f then return [i,e,f]; fi;
    od; od; od;
    return fail;
  end;
  Print("MAP m=",m," a=",ExponentsOfPcElement(pcs,Image(iso,L[2])),
        " b=",ExponentsOfPcElement(pcs,Image(iso,L[3])),
        " z=",ExponentsOfPcElement(pcs,Image(iso,L[4])),
        " words=",[WordInC4(Image(iso,L[2]),K,N),WordInC4(Image(iso,L[3]),K,N),
                    WordInC4(Image(iso,L[4]),K,N)],"\n");
od;
QUIT_GAP(0);;
