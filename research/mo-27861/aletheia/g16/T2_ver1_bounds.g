# T2 verifier: order bounds of Section 5 with exponents truncated at e = log2 exp Z(G).
SizeScreen([200,40]);;
Lg:=n->LogInt(n,2);;
cnt:=rec(v0:=0,b8:=0,b9:=0,tight0:=0,tight8:=0,tight9:=0);;
Zk:=function(G,k) local i,hom,K; K:=TrivialSubgroup(G);
  for i in [1..k] do hom:=NaturalHomomorphismByNormalSubgroup(G,K); K:=PreImage(hom,Centre(Image(hom))); od;
  return K; end;;
T2VTest:=function(G)
  local Z,n,e,beta,b,p,v,d,ub,c3;
  if IsCyclic(G) then return; fi;
  Z:=Centre(G); n:=Lg(Size(Z)); e:=Lg(Exponent(Z)); p:=Lg(Size(G));
  beta:=Reversed(SortedList(List(AbelianInvariants(G),Lg)));
  d:=Length(beta);
  b:=List(beta{[2..d]},x->Minimum(x,e));   # b[1]=b_2,...
  v:=Lg(Index(G,Zk(G,2)));
  if v=0 then
    ub:=n+b[1]+Sum(b);
    if p>ub then Print("FAIL v0 ",IdGroup(G),"\n"); Error(); fi;
    cnt.v0:=cnt.v0+1; if p=ub then cnt.tight0:=cnt.tight0+1; fi;
  elif b[1]<e then
    ub:=n+1+v*(v-1)/2+b[1]+Sum(b);
    if p>ub then Print("FAIL (8) ",IdGroup(G),"\n"); Error(); fi;
    cnt.b8:=cnt.b8+1; if p=ub then cnt.tight8:=cnt.tight8+1; fi;
    if Index(G,Zk(G,3))=1 then
      c3:=n+2*b[1]+Sum(b)+Sum([1..d-1],i->i*b[i]);
      if p>c3 then Print("FAIL (9) ",IdGroup(G),"\n"); Error(); fi;
      cnt.b9:=cnt.b9+1; if p=c3 then cnt.tight9:=cnt.tight9+1; fi;
    fi;
  fi;
end;;
for n in [8,16,32,64,128] do
  for i in [1..NrSmallGroups(n)] do T2VTest(SmallGroup(n,i)); od;
  Print("through ",n,": ",cnt,"\n");
od;
for i in Filtered([1..NrSmallGroups(256)],i->i mod 4=1) do T2VTest(SmallGroup(256,i)); od;
Print("256 stride 4: ",cnt,"\n");
Print("T2 VER1 BOUNDS DONE\n");
QUIT;

