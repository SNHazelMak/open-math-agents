Read("../r8_yes/build.g");;
Read("../../evolve/evaluate.g");;
Last9:=function(rows)
  local U,V,H,q,s,r,J,row,p,M,N,D,A,B,x,y,ss,rr,i,j,L,R,F,Q,cs,u,v,k,w,c,om,on,
    count,hist,ix,id,ab,cent,sign,first,pair,n,nd,C,di,nt;
  U:=CyclicGroup(IsPcGroup,4); V:=QuaternionGroup(IsPcGroup,8);
  H:=DirectProduct(U,U,V); q:=MinimalGeneratingSet(V);
  s:=Image(Embedding(H,1),MinimalGeneratingSet(U)[1])*Image(Embedding(H,3),q[1]);
  r:=Image(Embedding(H,2),MinimalGeneratingSet(U)[1])*Image(Embedding(H,3),q[2]);
  J:=Subgroup(H,[s,r]); count:=0; hist:=List([1..15],a->0); nt:=0;
  if Size(J)<>32 or Size(Centre(J))<>8 then Error("cover"); fi;
  for row in rows do
    p:=Build8(256,row[1],row[3]); M:=p[2]; N:=p[3]; D:=p[4];
    count:=count+1;
    if AbelianInvariants(Centre(M))<>AbelianInvariants(Centre(N)) then Print("CENTRE ",count,"\n"); continue; fi;
    A:=Intersection(Centre(M),DerivedSubgroup(M));
    if not IsElementaryAbelian(A) then Error("twist domain"); fi;
    B:=DirectProduct(M,J); i:=Embedding(B,1); j:=Embedding(B,2);
    x:=First(MinimalGeneratingSet(M),a->not a in D); y:=First(MinimalGeneratingSet(M),a->not a in ClosureGroup(D,x));
    ss:=Image(i,x)*Image(j,s); rr:=Image(i,y)*Image(j,r);
    L:=ClosureGroup(Image(i,D),[ss,rr]);
    if Size(L)<>8*Size(M) then Error("graph"); fi;
    on:=Number(AsList(N),a->Order(a)<=2);
    cs:=List([x,y,x*y],z->List(AsList(D),d->(z*d)^2));
    n:=Number(AsList(D),a->Order(a)<=2); nd:=0;
    for u in A do for v in A do for k in A do
      if Runtime()-start9>cap9 then Print("LIMIT ",count," ",nt,"\n"); return; fi;
      nt:=nt+1; w:=u*v*k;
      om:=n+Number(cs[1],a->a=u)+Number(cs[2],a->a=v)+Number(cs[3],a->a=w);
      if om<>on then hist[1]:=hist[1]+1; continue; fi;
      R:=Subgroup(L,[Image(i,u)*Image(j,s^2),Image(i,v)*Image(j,r^2),Image(i,k)*Image(j,Comm(s,r))]);
      if not IsSubset(Centre(L),R) or Size(R)<>8 then Error("relations"); fi;
      Q:=L/R; nd:=nd+1;
      if Size(Q)<>Size(M) or Number(AsList(Q),a->Order(a)<=2)<>on then Error("direct count"); fi;
      if AbelianInvariants(Centralizer(Q,DerivedSubgroup(Q)))<>AbelianInvariants(Centralizer(N,DerivedSubgroup(N))) then
        hist[2]:=hist[2]+1; continue;
      fi;
      pair:=[EvInv(Q),EvInv(N)]; ix:=First([1..14],t->pair[1][t]<>pair[2][t]);
      if ix=fail then Print("ISOTEST ",count," ",IsomorphismGroups(Q,N)<>fail,"\n"); else
        hist[ix+1]:=hist[ix+1]+1; Print("OTHER ",count," ",ix,"\n");
      fi;
    od; od; od;
    Print("LAST ",count," ",Size(A)," ",nd," ",hist,"\n");
  od;
  Print("ALLDONE ",count," 1 ",nt," ",hist," ",Runtime()-start9,"\n");
end;;
