Read("../r8_yes/build.g");;
Read("rotated.g");;
Quotient9:=function(rows)
  local row,p,m,n,z,q,a,b,fn,i,f,h,d,ids,count;
  ids:=[]; count:=0;
  f:=function(X)
    local Q;
    Q:=X/Centre(X);
    return [IdGroup(Q),IdGroup(FrattiniSubgroup(X)),AbelianInvariants(Centre(X)),
      IdGroup(DerivedSubgroup(X)),Size(Centralizer(X,DerivedSubgroup(X)))];
  end;
  for row in rows do
    if Runtime()-start9>cap9 then Print("LIMIT ",count," ",Length(ids),"\n"); return; fi;
    AddSet(ids,row[1]); count:=count+1;
    p:=Build8(256,row[1],row[3]); m:=p[2]; n:=p[3]; d:=p[4];
    a:=f(m); b:=f(n);
    z:=Intersection(Centre(p[1]),DerivedSubgroup(m));
    h:=List(AsList(z),Order);
    Print("QUOTIENT ",count," ",row[1]," ",a," ",b," ",Collected(h)," ",Size(Intersection(Centre(m),DerivedSubgroup(m))),"\n");
  od;
  Print("ALLDONE ",count," ",Length(ids)," ",Runtime()-start9,"\n");
end;;
