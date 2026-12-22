SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
st:=rec(groups:=0,cfg:=0,eq:=0,cfgEqAb:=0,eqEqAb:=0,ex:=[]);;
Scan:=function(n,ids,tmax)
 local id,P,ab,Ms,tt,tr,N,G,M,gab,t0,a,b;
 t0:=Runtime();
 for id in ids do
  if Runtime()-t0>tmax then Print("TIMECAP ",n," ",id,"\n"); return; fi;
  P:=SmallGroup(n,id); ab:=AbelianInvariants(P);
  if IsAbelian(P) or Length(ab)<3 or not ForAny(ab,x->x mod 4=0) or Length(ab)>5 then continue; fi;
  st.groups:=st.groups+1;
  Ms:=EvKernelsToC4(P); tt:=EvTriples(P);
  for tr in tt[2] do
   N:=tr[1]; G:=tt[1]{tr[2]};
   if not ForAll(G,X->not IsSubset(DerivedSubgroup(N),CommutatorSubgroup(N,X))) then continue; fi;
   gab:=List(G,X->Size(X)/Size(DerivedSubgroup(X)));
   for M in Ms do
    if ClosureGroup(M,N)<>P then continue; fi;
    st.cfg:=st.cfg+1;
    a:=Index(N,CommutatorSubgroup(N,P)); b:=Index(M,CommutatorSubgroup(M,P));
    if a=b then st.eq:=st.eq+1; fi;
    if Length(Set(gab))=1 then st.cfgEqAb:=st.cfgEqAb+1; if a=b then st.eqEqAb:=st.eqEqAb+1; elif Length(st.ex)<3 then Add(st.ex,[n,id,a,b,IdGroup(M),IdGroup(N)]); fi; fi;
   od;
  od;
 od;
end;;
Scan(64,[1..267],100000);
Scan(128,[1..2328],400000);
Print("H8 C1 without M~N: groups ",st.groups," faithful Case-2 configs ",st.cfg," with |N:[N,P]|=|M:[M,P]| ",st.eq," ; equal-|G_v^ab| configs ",st.cfgEqAb," of which equal ",st.eqEqAb," ex ",st.ex,"\n");
QUIT;
