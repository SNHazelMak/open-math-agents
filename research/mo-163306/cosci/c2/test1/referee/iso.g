SizeScreen([4000,24]);;
Read("cosci/c2/test1/rootlib.g");;
CheckNear:=function(file)
 local P,t,M,N,ms,r,G,st,count,exact,bad,ab,v,rec1,inv,cp;
 st:=Runtime();Read(file);P:=ValueGlobal("Candidate")();
 t:=EvTriples(P);ms:=EvKernelsToC4(P);inv:=List(ms,EvInv);
 count:=0;exact:=0;bad:=0;v:=0;cp:=0;
 for r in t[2] do
  if Runtime()-st>120000 then Print("CPU cap\n");break;fi;
  N:=r[1];G:=t[1]{r[2]};ab:=EvInv(N);v:=v+1;
  for M in ms{Positions(inv,ab)} do
   if ClosureGroup(M,N)<>P then continue;fi;
   count:=count+1;
   if Centralizer(P,N)=Centre(N) and Length(Set(G,AbelianInvariants))=1 then cp:=cp+1;fi;
   if EvIso(M,N) then exact:=exact+1;fi;
   rec1:=[Length(Set(G,EvInv)),Length(Set(G,RtSig)),List(G,Y->Number(Y,x->x^2=One(Y)))];
   if count=1 then Print(file," first marking ",v," EvInv/RtSig types, square roots of identity: ",rec1," exact ",exact,"\n");fi;
   if rec1[1]<>2 or not (rec1[2] in [2,3]) then bad:=bad+1;fi;
  od;
 od;
 Print(file," visited 1 group, N ",v,", EvInv marks ",count,", exact ",exact,", eligible ",cp,", unexpected ",bad,", ms ",Runtime()-st,"\n");
end;;
CheckNear("evolve/cands/g9_A1.g");
CheckNear("evolve/cands/g10_B2.g");
