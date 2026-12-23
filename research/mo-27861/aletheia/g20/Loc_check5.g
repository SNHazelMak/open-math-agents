Read("../screenlib.g");;
ScreenSelfTest();
LocMetacyclic := function(p,a,h,b)
  local k,f,g,col,t,i,j;
  k:=h+a;
  f:=FreeGroup(IsSyllableWordsFamily,b+k);
  g:=GeneratorsOfGroup(f);
  col:=SingleCollector(f,List(g,x->p));
  for i in [1..b+k-1] do
    if i=b then SetPower(col,i,g[b+h+1]); else SetPower(col,i,g[i+1]); fi;
  od;
  for i in [1..b] do
    for j in [b+1..b+k] do
      t:=PowerModInt(1+p^a,p^(i-1),p^(b+k-j+1));
      SetConjugate(col,j,i,Product([j..b+k],r->g[r]^(QuoInt(t,p^(r-j)) mod p)));
    od;
  od;
  return GroupByRws(col);
end;;
LocTest := function(p,a,h,b,second)
  local k,q,u,e,P,x,y,s,r,d,G,A,iso,B,Z,images,beta;
  k:=h+a; q:=1+p^a; u:=1+p^(h-a); e:=b-h+a;
  P:=LocMetacyclic(p,a,h,b);
  x:=GeneratorsOfGroup(P)[1]; y:=GeneratorsOfGroup(P)[b+1];
  if Size(P)<>p^(b+k) or Order(y)<>p^k or x^(p^b)<>y^(p^h)
      or y^x<>y^q or Size(Centre(P))<>p^e or Order(x^(p^h))<>p^e then
    Error("input presentation");
  fi;
  images:=List([[x*y,y],[x,y^q],[x^u,x^(p^(b-a))*y]],
    pair->GroupHomomorphismByImages(P,P,[x,y],pair));
  if fail in images or not ForAll(images,IsBijective) then Error("generator"); fi;
  G:=AutomorphismGroup(P);
  if Size(G)<>p^(b+k+a) then Error("first order"); fi;
  iso:=IsomorphismPcGroup(G); A:=Image(iso);
  s:=Image(iso,images[1]); r:=Image(iso,images[2]); d:=Image(iso,images[3]);
  if Size(Group(s,r,d))<>Size(A) or Size(Centre(A))<>p^e
    or Order(d^(p^a))<>p^e or not d^(p^a) in Centre(A) then Error("generation"); fi;
  beta:=GroupHomomorphismByImages(A,A,[s,r,d],[s^q,r,d^q]);
  if beta=fail or not IsBijective(beta) then Error("beta"); fi;
  Print("p,a,h,b=",[p,a,h,b]," orders=",Size(P)," ",Size(A),
    " expZ=",p^e," beta=OK Aab=",AbelianInvariants(A),"\n");
  if second then
    B:=AutomorphismGroup(A);
    if IsPGroup(B) then
      Z:=Centre(Image(IsomorphismPcGroup(B)));
    else
      Z:=Centre(B);
    fi;
    if p^(e-Minimum(a,h-a)) mod Exponent(Z)<>0 then Error("bound"); fi;
    Print("  |B|=",Size(B)," expZB=",Exponent(Z),
      " bound=",p^(e-Minimum(a,h-a)),"\n");
  fi;
end;;
for p in [3,5,7] do LocTest(p,1,2,3,true); od;
for param in [[1,2,4],[1,2,6],[1,3,4],[1,3,5],[1,4,5],[2,3,5],[2,4,6]] do
  LocTest(3,param[1],param[2],param[3],true);
od;
Print("CHECK 5 END\n");
QUIT_GAP(0);
