SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Independent FF screen: enumerate all Case-2 markings (M,N) with M~N (IdGroup) and test R1/R2'.
Screen:=function(n,ids)
 local st,i,P,hom,A,subs,c4,v4,M,N,D,h,Q,XX,C,G,idM,k,good,t0,dev;
 st:=rec(case2:=0,k:=[0,0,0,0],r1fail:=0,r2fail:=0,ex:=[]); t0:=Runtime();
 for i in ids do
  P:=SmallGroup(n,i);
  if Length(AbelianInvariants(P))<3 or Maximum(AbelianInvariants(P))<4 then continue; fi;
  hom:=NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P)); A:=Image(hom);
  subs:=Filtered(AllSubgroups(A),s->Index(A,s)=4);
  c4:=List(Filtered(subs,s->IsCyclic(A/s)),s->PreImage(hom,s));
  v4:=List(Filtered(subs,s->not IsCyclic(A/s)),s->PreImage(hom,s));
  for N in v4 do
   for M in c4 do
    if ClosureGroup(M,N)<>P then continue; fi;
    idM:=IdGroup(M);
    if IdGroup(N)<>idM then continue; fi;
    st.case2:=st.case2+1;
    D:=Intersection(M,N); h:=NaturalHomomorphismByNormalSubgroup(P,D); Q:=Image(h);
    XX:=List(Filtered(NormalSubgroups(Q),x->Size(x)=4 and not IsCyclic(Q/x) and Size(Intersection(x,Image(h,M)))=1),x->PreImage(h,x));
    Assert(0,Length(XX)=4 and N in XX);
    C:=Filtered(XX,x->x<>N); G:=List(C,x->IdGroup(ClosureGroup(N,x)));
    good:=Filtered([1..3],j->IdGroup(C[j])=idM); k:=Length(good);
    st.k[k+1]:=st.k[k+1]+1;
    if k mod 2=0 then st.r1fail:=st.r1fail+1; if Length(st.ex)<3 then Add(st.ex,[n,i,"R1",k]); fi; fi;
    if k=1 and Number(G,g->g=G[good[1]])>1 then st.r2fail:=st.r2fail+1; if Length(st.ex)<6 then Add(st.ex,[n,i,"R2"]); fi; fi;
   od;
  od;
 od;
 Print("ORDER ",n," ids ",Length(ids)," ms ",Runtime()-t0," ",st,"\n");
end;;
Screen(32,[1..NrSmallGroups(32)]);
Screen(64,[1..NrSmallGroups(64)]);
Screen(128,[1..NrSmallGroups(128)]);
QUIT;
