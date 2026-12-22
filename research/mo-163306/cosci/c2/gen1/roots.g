Skip1:=true;;
Read("cosci/c2/gen1/check.g");;
Root1:=function(X)
 local e,r,a,b,i,pi,cl,z,sz,c,j;
 e:=AsSSortedList(X);r:=List(e,x->[]);c:=List(e,x->0);
 for cl in ConjugacyClasses(X) do
  for z in AsList(cl) do c[PositionSorted(e,z)]:=Size(cl);od;
 od;
 pi:=List(e,x->PositionSorted(e,x^2));
 for i in [1..Length(e)] do Add(r[pi[i]],i);od;
 a:=Filtered([1..Length(e)],i->not IsOne(e[i]) and not IsEmpty(r[i]));
 return Collected(List(a,i->[Order(e[i]),c[i],Length(r[i]),Collected(List(r[i],j->[c[j],Length(r[j])]))]));
end;;
Read("cosci/c1/test3/cand_h1weak.g");;
hr1:=H1Data();;
for tr1 in Concatenation(List([A1,A2,B1],m->[m[2],m[3],OurG(m)]),[[hr1.M,hr1.N,hr1.G]]) do
 Print("root invariant kernel equal, #types of G ",Root1(tr1[1])=Root1(tr1[2])," ",Length(Set(tr1[3],Root1)),"\n");
od;
Chk1:=function()
local i,p,t,Ms,r,N,M,g,s,a,stat,v,st,L;
 st:=Runtime();stat:=[0,0];v:=0;
 for i in [1..2328] do
 if Runtime()-st>90000 then break;fi;
 p:=SmallGroup(128,i);v:=v+1;
 if Length(AbelianInvariants(p))<3 or not ForAny(AbelianInvariants(p),x->x mod 4=0) then continue;fi;
 Ms:=EvKernelsToC4(p);t:=EvTriples(p);
 for r in t[2] do
  N:=r[1]; if IsAbelian(N) or Centralizer(p,N)<>Centre(N) then continue;fi;
  g:=t[1]{r[2]};
  if Length(Set(g,AbelianInvariants))>1 then continue;fi;
  L:=Filtered(Ms,M->IdGroup(M)=IdGroup(N) and ClosureGroup(M,N)=p);
  if Length(L)>0 then
    stat[1]:=stat[1]+Length(L);
    if Length(Set(g,Root1))=1 then stat[2]:=stat[2]+Length(L);fi;
  fi;
 od;
 od;
 Print("visited ",v+4," eligible, all equal ",stat,"\n");
end;;
Chk1();
