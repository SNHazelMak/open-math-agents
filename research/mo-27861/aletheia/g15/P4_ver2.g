# Independent P4 coverage check. Use direct homomorphism enumeration and
# individual involutions, not the screen's subspace inversion or SNF.
SizeScreen([220,100]);;
P4VHom:=function(a,b)
  return Product(Cartesian(a,b),p->Gcd(p[1],p[2]));
end;;
P4VR:=function(G,z,mult)
  local ep,C,K,D,B,vals,rows,x,y,chi,ans,ims,sz;
  ep:=EpimorphismSchurCover(G); C:=Source(ep); K:=Kernel(ep);
  if not IsSubgroup(Centre(C),K) or not IsSubgroup(DerivedSubgroup(C),K)
      or SortedList(AbelianInvariants(K))<>SortedList(mult) then Error("bad cover"); fi;
  D:=AbelianGroup(z); B:=IndependentGeneratorsOfAbelianGroup(K);
  vals:=List(B,b->Filtered(Elements(D),a->IsOne(a^Order(b))));
  sz:=Product(vals,Length);
  if sz<>P4VHom(mult,z) then Error("bad map count"); fi;
  rows:=[];
  for x in Elements(Centre(G)) do
    if Order(x)<>2 then continue; fi;
    y:=PreImagesRepresentative(ep,x);
    Add(rows,Set(GeneratorsOfGroup(C),g->Comm(y,g)));
  od;
  ans:=0;
  for ims in Cartesian(vals) do
    chi:=GroupHomomorphismByImagesNC(K,D,B,ims);
    if ForAll(rows,r->ForAny(r,b->not IsOne(Image(chi,b)))) then ans:=ans+1; fi;
  od;
  return [ans,sz];
end;;
P4VRange:=function(N,ids)
  local zlist,n,j,L,z,G,i,W,S,s,d,H,mult,az,aI,row,good,stats,actual,base,rr;
  zlist:=[];
  for n in [4,8,16,32,64] do
    if n*N<512 or (N<=16 and n*N<>512) then continue; fi;
    for j in [1..NrSmallGroups(n)] do
      L:=SmallGroup(n,j);
      if IsAbelian(L) and Exponent(L)>2 then
        Add(zlist,[AbelianInvariants(L),Size(AutomorphismGroup(L))]);
      fi;
    od;
  od;
  actual:=[]; stats:=[0,0,0,0,0];
  for i in ids do
    G:=SmallGroup(N,i);
    if IsAbelian(G) then continue; fi;
    stats[1]:=stats[1]+1;
    W:=SortedList(AbelianInvariants(G)); d:=Length(W);
    if Maximum(W)<4 and d>=4 and N=256 then
      # A noncyclic Z needs Hom order >= 8 * 4^(d-1), and |G:Z(G)| >= 4.
      continue;
    fi;
    S:=AbelianInvariants(Centre(G)); s:=Product(S);
    if 4*2^(d-1)*N>512*s then continue; fi;
    mult:=fail; aI:=fail;
    for row in zlist do
      z:=row[1]; az:=row[2];
      if Length(z)=1 and Maximum(W)<4 then continue; fi;
      base:=Product(z)*P4VHom(W{[1..d-1]},z);
      if N*base>512*s then continue; fi;
      H:=List(Cartesian(W,z),p->Gcd(p[1],p[2]));
      if Product(H)>=s*Product(z) then continue; fi;
      if ForAny([2,4,8,16,32,64,128],q->Number(S,a->a>=q)>Number(H,a->a>=q)) then continue; fi;
      stats[2]:=stats[2]+1;
      if mult=fail then mult:=AbelianInvariantsMultiplier(G); fi;
      if mult=[] or Maximum(mult)<Maximum(S) then continue; fi;
      if aI=fail then aI:=Size(AutomorphismGroup(G)); fi;
      if az*aI>=512*P4VHom(mult,z) then continue; fi;
      stats[3]:=stats[3]+1;
      rr:=P4VR(G,z,mult); good:=rr[1]; stats[4]:=stats[4]+rr[2];
      Print("direct ",[N,i,z,good,rr[2],az*aI],"\n");
      if az*aI<=512*good then Add(actual,[N,i,Reversed(SortedList(z)),good]); fi;
    od;
  od;
  stats[5]:=Length(actual);
  Print("N=",N," IDs=",ids[1],"..",ids[Length(ids)]," stats=",stats," pairs=",Set(actual),"\n");
end;;
jobs:=[[128,[1..335]],[128,[336..630]],[128,[631..1090]],[256,[1..333]],[256,[28047..56092]]];;
parts:=[1..Length(jobs)];;
if IsBound(GAPInfo.SystemEnvironment.P4_PART) then
  parts:=[Int(GAPInfo.SystemEnvironment.P4_PART)];
fi;
for part in parts do
  P4VRange(jobs[part][1],jobs[part][2]);
  Print("PART ",part," COMPLETE\n");
od;
QUIT;
