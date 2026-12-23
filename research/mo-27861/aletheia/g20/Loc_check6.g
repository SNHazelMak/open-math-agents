Read("../screenlib.g");;
ScreenSelfTest();
LocInput := function(p,a,h,d,b)
  local k,f,g,col,t,i,j,P;
  k:=h+a;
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
  P:=GroupByRws(col);
  return P;
end;;
LocRun := function(p,a,h,d,b,tower)
  local P,x,y,k,c,e,q,r,u,H,J,s,m,n,C,X,i,T,f,v,L,K,g,PS,gen,beta,iso,A,B,z,prod;
  k:=a+h; c:=k-d; e:=b-h+d;
  q:=1+p^a; r:=1+p^d; u:=1+p^(h-d);
  H:=p^(b-a); J:=p^d*H;
  P:=LocInput(p,a,h,d,b);
  x:=GeneratorsOfGroup(P)[1]; y:=GeneratorsOfGroup(P)[b+1];
  if Size(P)<>p^(b+k) or Order(y)<>p^k or x^(p^b)<>y^(p^c)
    or y^x<>y^q or Exponent(Centre(P))<>p^e then Error("input"); fi;
  gen:=List([[x*y,y],[x,y^r],[x^u,x^H*y],[x,x^J*y]],
    pair->GroupHomomorphismByImages(P,P,[x,y],pair));
  if fail in gen or not ForAll(gen,IsBijective) then Error("bad generator"); fi;
  s:=gen[1]; m:=gen[2]; n:=gen[3]; X:=gen[4]; C:=n^(p^d);
  if Order(C)<>p^e or not ForAll(gen,g->g*C=C*g)
     or m^-1*s*m<>s^r or n^-1*m*n<>X*m or n^-1*X*n<>X^u
     or m*X<>X^r*m then
    Print([p,a,h,d,b]," order ",Order(C)," central ",List(gen,g->g*C=C*g),
      " laws ",[m^-1*s*m=s^r,n^-1*m*n=X*m,n^-1*X*n=X^u,m*X=X^r*m],"\n");
    Error("presentation");
  fi;
  # GAP composes on the right. Strip the S and C factors of Y S Y^-1
  # to check that the residual map fixes x and is fixed by beta.
  for i in [1,2] do
    T:=[n,X][i]; K:=[H,J][i]; f:=[u,1][i];
    L:=(1+K*PowerModInt(f,-1,p^(b+d))) mod p^(b+d);
    g:=GroupHomomorphismByImages(P,P,[x,y],[x^L,y^L]);
    v:=PowerModInt(QuoInt(PowerModInt(q,f+K,p^(k+a))-1,p^a),-1,p^k);
    PS:=g^-1*T^-1*s*T*s^-v;
    if Image(PS,x)<>x or not Image(PS,y)*y^-1 in Centre(P) then Error("residual"); fi;
    if (T^q)^-1*s^q*T^q<>g^q*PS*s^(q*v) then Error("beta relation"); fi;
  od;
  Print("generator and beta relations OK p,a,h,d,b=",[p,a,h,d,b]," |P|=",Size(P),"\n");
  if not tower then return; fi;
  A:=AutomorphismGroup(P);
  if Size(A)<>p^(b+k+2*a-d) then Error("A"); fi;
  iso:=IsomorphismPcGroup(A); A:=Image(iso);
  gen:=List(gen,g->Image(iso,g));
  if Size(Group(gen))<>Size(A) or Size(Centre(A))<>p^e then Error("Z(A)"); fi;
  beta:=GroupHomomorphismByImages(A,A,gen,[gen[1]^q,gen[2],gen[3]^q,gen[4]]);
  if beta=fail or not IsBijective(beta) then Error("beta"); fi;
  B:=AutomorphismGroup(A);
  if IsPGroup(B) then z:=Centre(Image(IsomorphismPcGroup(B))); else z:=Centre(B); fi;
  if p^Maximum(a,e-Minimum(a,h-d)) mod Exponent(z)<>0 then Error("bound"); fi;
  if [a,h,d]=[1,2,1] and (Size(B)<>p^(b+6) or Exponent(z)<>p^(b-2)) then Error("exact"); fi;
  Print(" |A|=",Size(A)," |B|=",Size(B)," expZ(A)=",p^e," expZ(B)=",Exponent(z),"\n");
end;;
for p in [3,5,7] do
  for param in [[2,2,1,4],[2,3,1,5],[3,2,1,5],[3,3,2,6],[3,5,2,9],[4,3,1,8]] do
    LocRun(p,param[1],param[2],param[3],param[4],false);
  od;
od;
for p in [3,5,7] do LocRun(p,1,2,1,3,true); od;
for b in [4..6] do LocRun(3,1,2,1,b,true); od;
LocRun(3,2,2,1,4,true);
Print("CHECK 6 END\n");
QUIT_GAP(0);
