Read("diagnose.g");;
Read("check.g");;
Read("rotated.g");;
CheckProfile9:=function(id,data,ui)
  local D,e,g,h,a,b,c,t,d,u,p,xs,moved,orders,actual,eval,est,i,v,cnt,other;
  D:=SmallGroup(256,id); e:=AsList(D); g:=MinimalGeneratingSet(D);
  h:=l->GroupHomomorphismByImages(D,D,g,e{l});
  a:=h(data[1]); b:=h(data[2]); t:=h(data[3]); c:=b^t;
  d:=e[data[4]]; u:=e[ui]; v:=Image(t,u);
  p:=Rotated9(id,data,ui);
  orders:=function(X) return Collected(List(Difference(AsList(X),AsList(p[4])),Order)); end;
  actual:=List([p[2],p[3]],orders);
  xs:=List(e,x->2*Order(u*d*Image(b*a^2,x)*x));
  moved:=List(e,x->2*Order(u*Image(b,x)*x));
  if Collected(moved)<>Collected(List(e,x->2*Order(v*Image(c,x)*x))) then Error("unshifted orbit"); fi;
  est:=[Collected(Concatenation(moved,xs,xs))];
  xs:=List(e,x->4*Order(d*Image(a^3,x)*Image(a^2,x)*Image(a,x)*x));
  Add(est,Collected(Concatenation(List(e,x->2*Order(d*Image(a^2,x)*x)),xs,xs)));
  if est<>actual then Error("profile disagreement"); fi;
  Print("PROFILE ",id," ",ui," ",actual," PHI ",PhiCheck9(p)," Z2 ",
    List([p[2],p[3]],x->Size(UpperCentralSeries(x)[Length(UpperCentralSeries(x))-2])),"\n");
end;;
Direct9:=function()
  local s,f,p,n;
  n:=0;
  for f in ["cand_Q128.g","cand_Q256.g","cand_R53066.g"] do
    if Runtime()-start9>cap9 then Print("LIMIT ",n,"\n"); return; fi;
    Read(f); p:=Marking9(); n:=n+1;
    Print("DIRECT ",f," ",PhiCheck9(p),"\n"); Check9(p);
  od;
  for s in [[53079,[[128,137,4,5,6],[2,64,4,5,6],[2,3,4,6,28],9],28],
            [53054,[[15,63,27,31,6],[2,129,4,5,6],[2,3,4,24,74],1],74],
            [53066,[[48,208,27,31,34],[2,140,4,5,6],[2,3,4,33,216],1],9]] do
    if Runtime()-start9>cap9 then Print("LIMIT ",n,"\n"); return; fi;
    CheckProfile9(s[1],s[2],s[3]); n:=n+1;
  od;
  Print("ALLDONE ",n," 5 distinct base IDs ",Runtime()-start9,"\n");
end;;
