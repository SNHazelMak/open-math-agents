SizeScreen([4000,24]);;
Read("cand_central.g");;
Read("../../evolve/evaluate.g");;
CheckCentral := function(e)
  local b,P,M,N,D,h,Q,G,i,r;
  b:=CentralBuild(e); P:=b[1]; M:=b[2]; N:=b[3]; D:=Intersection(M,N);
  if Size(P)<>2^(2*e+5) or Index(P,D)<>16 or not IsSubset(Centre(P),D) or
     AbelianInvariants(M)<>[2^(e+1),2^(e+2)] or
     AbelianInvariants(N)<>AbelianInvariants(M) then
    Error("unexpected central model");
  fi;
  h:=NaturalHomomorphismByNormalSubgroup(P,N); Q:=Image(h);
  G:=List(Filtered(Elements(Q),x->x<>One(Q)),x->PreImage(h,Subgroup(Q,[x])));
  r:=List(G,H->Number(H,x->x^(2^(e+1))=One(P)));
  if Length(Set(r))<>2 then Error("central model has unexpected power counts"); fi;
  Print("central model size=",Size(P)," M,N=",AbelianInvariants(M)," k=",e+1,
        " counts=",r," G abelianizations=",List(G,AbelianInvariants),"\n");
end;;
CheckCentral(1);
CheckCentral(2);
EvMain();
QUIT;
