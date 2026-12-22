Read("rotated.g");;
Read("explore.g");;
Post9:=function(rows)
  local row,n,ids,p,v,w,dif,best,F,H,M,N,P,D,good,hist;
  n:=0; ids:=[]; best:=15; hist:=[];
  for row in rows do
    if Runtime()-start9>cap9 then Print("LIMIT ",n," ",Length(ids)," ",Runtime()-start9,"\n"); return; fi;
    n:=n+1; AddSet(ids,row[1]);
    if row[2]=0 then p:=Build8(256,row[1],row[3]); else p:=Rotated9(row[1],row[3],row[2]); fi;
    P:=p[1]; M:=p[2]; N:=p[3]; D:=p[4]; F:=DerivedSubgroup(N); H:=DerivedSubgroup(M);
    good:=[RankPGroup(P) in [3..5],F<>H,Size(Intersection(F,H))>1,RankPGroup(F)>=3,
      Size(DerivedSubgroup(P))>Size(F),NilpotencyClassOfGroup(P)>=3,IsSubset(M,Omega(Centre(P),2,1)),
      NilpotencyClassOfGroup(N)>=3 or not IsElementaryAbelian(F)];
    if false in good then Add(hist,0); continue; fi;
    v:=EvInv(M); w:=EvInv(N); dif:=Filtered([1..14],i->v[i]<>w[i]);
    Add(hist,Length(dif));
    if Length(dif)<best or Length(dif)<=2 then
      best:=Minimum(best,Length(dif)); Print("BEST ",n," ",dif," ",row,"\n"); Inspect9(p);
    fi;
  od;
  Print("ALLDONE ",n," ",Length(ids)," ",Collected(hist)," ",Runtime()-start9,"\n");
end;;
