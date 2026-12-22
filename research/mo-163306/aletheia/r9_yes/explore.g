Read("../r8_yes/build.g");;
Read("twist.g");;
Read("../../evolve/evaluate.g");;
Inspect9:=function(p)
  local P,M,N,D,F,H,v,w,dif,res;
  P:=p[1]; M:=p[2]; N:=p[3]; D:=p[4]; F:=DerivedSubgroup(N); H:=DerivedSubgroup(M);
  v:=EvInv(M); w:=EvInv(N); dif:=Filtered([1..14],i->v[i]<>w[i]);
  res:=[Size(H),Size(F),Size(Intersection(H,F)),RankPGroup(F),RankPGroup(P),
    Number(AsList(M),x->not x in D and Order(x)=2),Number(AsList(N),x->not x in D and Order(x)=2),
    Size(DerivedSubgroup(FrattiniSubgroup(M))),Size(DerivedSubgroup(FrattiniSubgroup(N)))];
  Print("TEST ",res," ",dif," ",List(Filtered(dif,i->i<14),i->[v[i],w[i]]),"\n");
end;;
TwistProbe9:=function(p)
  local Q,w,u,C;
  Inspect9(p);
  Q:=QuaternionGroup(IsPcGroup,8); w:=First(AsList(Q),g->Order(g)=2);
  C:=AsList(Intersection(Centre(p[1]),p[4]));
  for u in C do
    if Runtime()-start9>cap9 then return; fi;
    if Order(u)=2 then
      Print("QUATERNION ",Position(C,u)," ");
      Inspect9(TwistWith9(p,Q,w,false,u));
    fi;
  od;
end;;
