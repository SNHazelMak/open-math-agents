SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
CupTest:=function(X)
 local F,S,p,Y,K,d,U,V,R,L,m,T,f,C,r,z;
 F:=FrattiniSubgroup(X); S:=ClosureGroup(CommutatorSubgroup(F,X),FrattiniSubgroup(F));
 p:=NaturalHomomorphismByNormalSubgroup(X,S); Y:=Image(p); K:=Image(p,F);
 d:=RankPGroup(Y);
 U:=NaturalHomomorphismByNormalSubgroup(Y,K);
 V:=List(AsList(Image(U)),x->PreImagesRepresentative(U,x));
 R:=List(V,x->List(ExponentsOfPcElement(Pcgs(Image(U)),Image(U,x)),i->i*Z(2)));
 L:=List(V,x->List(ExponentsOfPcElement(Pcgs(K),x^2),i->i*Z(2)));
 m:=RankMat(L); T:=[];
 for f in R do
  if IsZero(f) then continue; fi;
  C:=List([1..Length(R)],i->(R[i]*f)*R[i]);
  r:=RankMat(List([1..Length(R)],i->Concatenation(L[i],C[i])))-m;
  z:=RankMat(List([1..Length(R)],i->Concatenation(L[i],[R[i]*f])))-m;
  Add(T,[z,r]);
 od;
 return Collected(T);
end;;
Root1:=function(X)
 local e,r,a,i,pi,cl,z,c,j;
 e:=AsSSortedList(X);r:=List(e,x->[]);c:=List(e,x->0);
 for cl in ConjugacyClasses(X) do
  for z in AsList(cl) do c[PositionSorted(e,z)]:=Size(cl);od;
 od;
 pi:=List(e,x->PositionSorted(e,x^2));
 for i in [1..Length(e)] do Add(r[pi[i]],i);od;
 a:=Filtered([1..Length(e)],i->not IsOne(e[i]) and not IsEmpty(r[i]));
 return Collected(List(a,i->[Order(e[i]),c[i],Length(r[i]),Collected(List(r[i],j->[c[j],Length(r[j])]))]));
end;;
st:=rec(visited:=0,elig:=0,h1elig:=0,h1eq:=0,h3elig:=0,h3eq:=0,ex1:=[],ex3:=[],gpair:=0);;
Scan:=function(n,ids,tmax)
 local id,P,ab,Ms,tt,tr,N,G,ms,faith,cz,cup,rt,t0,M,c1,c3;
 t0:=Runtime();
 for id in ids do
  if Runtime()-t0>tmax then Print("TIMECAP ",n," ",id,"\n"); return; fi;
  P:=SmallGroup(n,id); ab:=AbelianInvariants(P); st.visited:=st.visited+1;
  if IsAbelian(P) or Length(ab)<3 or not ForAny(ab,x->x mod 4=0) or Length(ab)>5 then continue; fi;
  Ms:=EvKernelsToC4(P); tt:=EvTriples(P);
  for tr in tt[2] do
   N:=tr[1]; if IsAbelian(N) then continue; fi;
   G:=tt[1]{tr[2]};
   if Length(Set(G,AbelianInvariants))>1 then continue; fi;
   ms:=Filtered(Ms,M->ClosureGroup(M,N)=P and IdGroup(M)=IdGroup(N));
   if ms=[] then continue; fi;
   st.elig:=st.elig+Length(ms);
   faith:=ForAll(G,X->not IsSubset(DerivedSubgroup(N),CommutatorSubgroup(N,X)));
   cz:=Size(Centralizer(P,N))=Size(Centre(N));
   if faith then
     st.h1elig:=st.h1elig+Length(ms); cup:=List(G,CupTest);
     if Length(Set(cup))=1 then st.h1eq:=st.h1eq+Length(ms); if Length(st.ex1)<5 then Add(st.ex1,[n,id,IdGroup(N),List(G,IdGroup)]); fi; fi;
   fi;
   if cz then
     st.h3elig:=st.h3elig+Length(ms); rt:=List(G,Root1);
     if Length(Set(rt))=1 then st.h3eq:=st.h3eq+Length(ms); if Length(st.ex3)<5 then Add(st.ex3,[n,id,IdGroup(N),List(G,IdGroup)]); fi; fi;
   fi;
  od;
 od;
end;;
