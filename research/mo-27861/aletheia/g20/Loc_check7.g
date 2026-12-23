Read("../screenlib.g");;
ScreenSelfTest();

LocMetacyclicPC := function(p,a,h,d,b)
  local k,f,g,col,i,j,t;
  k:=a+h;
  f:=FreeGroup(IsSyllableWordsFamily,b+k);
  g:=GeneratorsOfGroup(f);
  col:=SingleCollector(f,List(g,x->p));
  for i in [1..b+k-1] do
    if i=b then SetPower(col,i,g[b+k-d+1]); else SetPower(col,i,g[i+1]); fi;
  od;
  for i in [1..b] do
    for j in [b+1..b+k] do
      t:=PowerModInt(1+p^a,p^(i-1),p^(b+k-j+1));
      SetConjugate(col,j,i,Product([j..b+k],r->g[r]^(QuoInt(t,p^(r-j)) mod p)));
    od;
  od;
  return GroupByRws(col);
end;;

LocVerify := function(p,a,h,d,b,depth)
  local k,e,q,r,u,H,J,P,x,y,gen,s,m,n,X,gamma,A,iso,pc,beta,B,Z,E,
        t,f,K,l,w,L,R,D0,i,scalar,vals,c;
  k:=a+h; e:=b-h+d; c:=k-d;
  q:=1+p^a; r:=1+p^d; u:=1+p^(h-d); H:=p^(b-a); J:=H*p^d;
  P:=LocMetacyclicPC(p,a,h,d,b);
  x:=GeneratorsOfGroup(P)[1]; y:=GeneratorsOfGroup(P)[b+1];
  if Size(P)<>p^(b+k) or Order(x)<>p^(b+d) or Order(y)<>p^k or
     x^(p^b)<>y^(p^c) or y^x<>y^q or Exponent(Centre(P))<>p^e then Error("P"); fi;
  gen:=List([[x*y,y],[x,y^r],[x^u,x^H*y],[x,x^J*y],[x^(1+p^h),y^(1+p^h)]],
    pair->GroupHomomorphismByImages(P,P,[x,y],pair));
  if fail in gen or not ForAll(gen,IsBijective) then Error("generators"); fi;
  s:=gen[1]; m:=gen[2]; n:=gen[3]; X:=gen[4]; gamma:=gen[5];
  if m^-1*s*m<>s^r or n^-1*m*n<>X*m or Order(gamma)<>p^e or
    not ForAll(gen,t->gamma*t=t*gamma) then Error("relations"); fi;
  # Test the conjugation identity (GAP compositions act on the right).
  for vals in [[1,0,0],[2,1,1],[p,1,2],[p+1,3,0]] do
    t:=n^vals[1]*X^vals[2]*m^vals[3];
    f:=PowerModInt(u,vals[1],p^(b+d));
    K:=H*QuoInt(u^vals[1]-1,u-1)+J*vals[2];
    for i in [1,2,p+1] do
      R:=t^-1*s^i*t;
      L:=(1+i*K*QuoInt(PowerModInt(q,PowerModInt(f,-1,p^(b+d)),p^(k+a))-1,p^a)) mod p^(b+d);
      # Solve for w without a discrete log in A.
      w:=(i*PowerModInt(r,vals[3],p^k)*QuoInt(PowerModInt(q,PowerModInt(f,-1,p^(b+d)),p^(k+a))-1,p^a)
          *PowerModInt(L,-1,p^k)) mod p^k;
      D0:=R*s^(-w);
      l:=PowerModInt(L,q-1,p^(b+d));
      scalar:=GroupHomomorphismByImages(P,P,[x,y],[x^l,y^l]);
      if Image(D0,x)<>x^L or t^-1*s^(q*i)*t<>D0*scalar*s^(q*w) then
        Error("conjugation");
      fi;
    od;
  od;
  Print("case ",[p,a,h,d,b]," identities OK |P|=",Size(P),"\n");
  if depth<1 then return; fi;
  A:=AutomorphismGroup(P);
  if Size(A)<>p^(b+k+2*a-d) then Error("A"); fi;
  iso:=IsomorphismPcGroup(A); pc:=Image(iso);
  gen:=List(gen,t->Image(iso,t));
  if Size(Group(gen{[1..3]}))<>Size(pc) or Centre(pc)<>Group(gen[5]) then Error("ZA"); fi;
  beta:=GroupHomomorphismByImages(pc,pc,gen{[1..3]},[gen[1]^q,gen[2],gen[3]^q]);
  if beta=fail or not IsBijective(beta) or Image(beta,gen[5])<>gen[5]^q then Error("beta"); fi;
  Print("  |A|=",Size(pc)," expZA=",p^e," beta OK\n");
  if depth<2 then return; fi;
  B:=AutomorphismGroup(pc);
  if IsPGroup(B) then Z:=Centre(Image(IsomorphismPcGroup(B))); else Z:=Centre(B); fi;
  E:=Maximum(a,e-Minimum(a,h-d));
  if p^E mod Exponent(Z)<>0 or E>=e then Error("bound"); fi;
  Print("  |B|=",Size(B)," p-group=",Set(FactorsInt(Size(B)))=[p],
        " expZB=",Exponent(Z)," bound=",p^E,"\n");
end;;
for p in [3,5,7] do
  for v in [[2,2,1,4],[2,3,1,5],[3,2,1,5],[3,3,2,6],[3,5,2,9],[4,3,1,8]] do
    LocVerify(p,v[1],v[2],v[3],v[4],0);
  od;
od;
for p in [3,5,7] do LocVerify(p,1,2,1,3,2); od;
for v in [[1,2,1,6],[1,4,1,5],[2,2,1,4],[2,3,2,5],[2,3,1,5],[3,2,1,5]] do
  LocVerify(3,v[1],v[2],v[3],v[4],2);
od;
Print("CHECK 7 END\n");
QUIT_GAP(0);
