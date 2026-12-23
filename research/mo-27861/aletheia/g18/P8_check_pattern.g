P8Pattern:=function(ps,c,z,M,mu)
  local k,ds,rankone,mat,R,rv,row,b,s,t,pat,l,target,j,i,w,p,need,
    large,pair,phi,ok,ind,binary,r,sym,all,dual,rr,res;
  if ForAll(ps,p->Length(p[2])<>1 or (p[6]<>11-p[5] and p[4]<>[4,2,2])) then return ps; fi;
  rankone:=[];
  for mat in mu do
    R:=List(mat*M,x->List([1..Length(z)],j->2*(x[j] mod z[j])/z[j]));
    b:=Set(Filtered(R,x->not IsZero(x)));
    if Length(b)=1 then
      s:=List(R,x->Number([x],y->not IsZero(y)));
      Add(rankone,[b[1],s]);
    fi;
  od;
  sym:=false;
  for s in rankone do
    for t in rankone do
      if s[1]<>t[1] and s[2]<>t[2] and
         [List(s[1]+t[1],x->x mod 2),List(s[2]+t[2],x->x mod 2)] in rankone then
        sym:=true; break;
      fi;
    od;
    if sym then break; fi;
  od;
  res:=[];
  for p in ps do
    w:=p[3];
    if P8JEnv("P8_DEEP",0)=1 and p[1]=10 and p[2]=[4] and p[4]=[4,2,2] and
       ForAll(M,x->IsEvenInt(x[Position(z,4)])) and w[2]=2 and w[1]>=8 then
      if Length(w)=4 then continue; fi;
      if Length(w)=3 and Length(c.d)=3 then
        if not sym or w[1]>2*Maximum(c.d) then continue; fi;
        target:=List(z,x->Number([x],y->y=4));
        dual:=List(c.d,x->Number([x],y->y>=4));
        if not [target,dual] in rankone then continue; fi;
      fi;
    fi;
    if Length(p[2])<>1 or p[6]<>11-p[5] then Add(res,p); continue; fi;
    l:=Length(z)-1;
    if l>=1 and rankone=[] then continue; fi;
    if l>=2 and not sym then continue; fi;
    if p[2]=[4] and w[1]>=8 and w[2]=2 and p[4][1]=4 and
       (l=0 or p[4][2]=2) then
      target:=List(z,x->Number([x],y->y=4));
      dual:=List(c.d,x->Number([x],y->y>=4));
      if not [target,dual] in rankone then continue; fi;
      if ForAll(M,x->IsEvenInt(x[Position(z,4)])) and
         Length(Set(List(rankone,x->x[1])))<Length(z) then continue; fi;
    fi;
    Add(res,p);
  od;
  return res;
end;;
