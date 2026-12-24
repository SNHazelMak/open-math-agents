LayerStats:=function()
 return rec(config:=0, moving:=0, opt:=0, nonescaping:=0, rank:=0, ext:=0, minrank:=0);
end;;
LayerCheck:=function(p,m,n,q,s)
 local w,u,r,d,v,b,td,tn,tm,i,h,j,k,allg,l,z,a,cp;
 s.config:=s.config+1;
 d:=q.D;w:=FBS(n);u:=FBS(m);r:=FBS(p);
 if not IsSubgroup(d,w) or ForAny(q.G,g->IsSubgroup(Centre(g),w)) then return;fi;
 s.moving:=s.moving+1;
 td:=Omega(d,2,1);tm:=Omega(m,2,1);tn:=Omega(n,2,1);
 i:=FBS(td);h:=FBS(tm);j:=FBS(tn);
 Assert(0,IsSubgroup(i,h) and IsSubgroup(i,j));
 for v in q.G do
  k:=FBS(Omega(v,2,1)); Assert(0,IsSubgroup(j,k));
 od;
 s.nonescaping:=s.nonescaping+1;
 b:=FBS(d);
 if not (IsSubgroup(d,u) and IsSubgroup(d,r) and Size(w)=2*Size(r) and Size(b)=2*Size(w)) then return;fi;
 s.rank:=s.rank+1;
 Assert(0,Size(i)>Size(b));
 Assert(0,Number(q.C,c->Size(FBS(c))=Size(w))<=1);
 if not IsSubgroup(d,tn) then s.ext:=s.ext+1;return;fi;
 s.opt:=s.opt+1;
 cp:=Centralizer(d,i);
 Assert(0,Centralizer(n,i)=cp and Centralizer(m,i)=cp);
 allg:=ForAll(q.G,g->FInv(g)>FInv(n));
 if allg then s.minrank:=s.minrank+1; Assert(0,Size(i)>=4*Size(b));fi;
end;;
FLayer:=function(p,id,m,n,s)
 LayerCheck(p,m,n,FData(p,m,n),LayerTotal);
end;;
