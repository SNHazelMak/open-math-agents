P8Filter:=function(p,row)
  local m,z,w,c,v,t,h,d,o,delta,u,r,e,f,b,zc,mi,k,l,sy,kr,cyc,phi,ik,a,rr,s,
      slot,iso,beta,bfr,i,g,bnd,w2,fl,lg,y,bb,jd,q,jr;
  m:=p[1]; z:=p[2]; w:=p[3]; c:=p[4]; v:=p[5]; t:=p[6]; h:=p[7];
  b:=row[3]; zc:=row[4]; mi:=row[5];
  d:=Length(w); o:=11-m; delta:=11-v-t; u:=m-v; r:=Length(z); e:=z[1]; f:=Length(c);
  k:=u+Lg(Product(b))-Lg(Product(w)); l:=f-1; sy:=l*(l+1)/2;
  kr:=0; phi:=(h=11-v or (r=1 and t=11-v)); jd:=Length(b);
  if r=1 and (l>=2 or delta=0 or o=1) then
    if sy>11-t or sy-delta>Length(zc) then return false; fi;
    while kr*(kr+1)/2<sy-delta do kr:=kr+1; od;
    if kr>Minimum(k,Length(mi),jd) then return false; fi;
    if sy=11-t and jd<v then return false; fi;
    if delta=0 and (sy+l>v or b[1]>2^(v-sy-l+2)) then return false; fi;
  fi;
  cyc:=u-k<=1 or f=1 or (d=jd and w[2]=2);
  if cyc and not Embeds(c,Concatenation(List(b,x->List(z,y->Gcd(x,y))))) then return false; fi;
  if phi then
    if f=1 or c[2]=2 then
      if e>b[1] then return false; fi;
    elif e>b[1]*c[2]/2 then return false; fi;
    if w[2]=2 and (Product(w)*e>=2^m or Product(b)=2^v) then return false; fi;
  fi;
  if d=jd and w[2]=2 and c[1]=e and (Product(w)*e>=2^m or Product(b)=2^v) then return false; fi;
  if Length(z)=1 and f>=2 and c[2]=2 and c[1]>b[1]*2 then return false; fi;
  if Length(c)=1 and c[1]>b[1] then return false; fi;
  w2:=List(w,x->x/2);
  fl:=Lg(HomCount(w2,z));
  if w[1]<=e then fl:=fl+1; fi;
  if d=2 and f>=2 then fl:=Maximum(fl,2*r); fi;
  if d*Maximum(kr,f-d+jd)+fl-r*d*(d-1)/2>u+Length(zc)+o-(t-h) then return false; fi;
  return true;
end;;
