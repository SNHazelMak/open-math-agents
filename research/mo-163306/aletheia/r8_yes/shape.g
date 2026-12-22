Read("bases.g");;
Shape8:=function(D,a,b,t,d)
  local c,g,e,ac,cl,z,u,v,om,on,cm,cn,cenq,dt,nt,mt,cN,cM;
  c:=b^t; e:=AsList(D); g:=MinimalGeneratingSet(D);
  ac:=function(x,f) return Image(f,x); end;
  cl:=function(ops)
    local K,i,h;
    K:=D; i:=0;
    while Size(K)>1 do
      h:=Concatenation(List(ops,f->List(GeneratorsOfGroup(K),x->x^-1*ac(x,f))));
      K:=ClosureGroup(CommutatorSubgroup(K,D),h);
      i:=i+1;
    od;
    return Maximum(1,i);
  end;
  cenq:=function(ops,cosets)
    local fixed;
    fixed:=Filtered(e,x->ForAll(ops,f->ac(x,f)=x));
    return Sum(cosets,f->Number(fixed,x->ForAll(g,y->ac(y,f)^x=y)));
  end;
  z:=a^2; u:=b*z; v:=c*u;
  dt:=List(e,x->2*Order(ac(x,c)*x));
  mt:=List(e,x->2*Order(d*ac(x,u)*x));
  nt:=List(e,x->4*Order(d*ac(x,a^3)*ac(x,z)*ac(x,a)*x));
  om:=Collected(Concatenation(dt,mt,mt));
  on:=Collected(Concatenation(List(e,x->2*Order(d*ac(x,z)*x)),nt,nt));
  cm:=cl([c,u]); cn:=cl([a]);
  cM:=cenq([c,u],[a^0,c,u,v]); cN:=cenq([a],[a^0,a,z,a^3]);
  return [[om,cm,cM],[on,cn,cN]];
end;;
Post8:=function(rows)
  local row,n,id,D,e,g,f,r,s,j,a,b,t,d;
  id:=-1;
  for row in rows do
    if IO_gettimeofday().tv_sec-Start8>425 then Print("LIMIT ",row[2],"\n"); return; fi;
    n:=row[1];
    if id<>row[2] then
      id:=row[2]; D:=SmallGroup(n,id); e:=AsList(D); g:=MinimalGeneratingSet(D);
      Print("BASIS ",id," ",List(g,x->Position(e,x)),"\n");
    fi;
    r:=row[3]; f:=l->GroupHomomorphismByImages(D,D,g,e{l});
    a:=f(r[1]); b:=f(r[2]); t:=f(r[3]); d:=e[r[4]];
    if not ForAll([a,b,t],x->x<>fail and IsBijective(x) and Image(x,d)=d)
        or Order(b)<>2 or Order(t)<>3 or b*b^t<>b^(t^2) or a*b<>b*a or a*t<>t*a
        or not ForAll(g,x->Image(a^4,x)=x^d) then Error("serialization"); fi;
    s:=Shape8(D,a,b,t,d);
    if Sum(Filtered(s[1][1],x->x[1]=2),x->x[2])<>Sum(Filtered(s[2][1],x->x[1]=2),x->x[2])
       and n=256 then Error("involution count"); fi;
    j:=First([1..3],i->s[1][i]<>s[2][i]);
    Print("SHAPE ",n," ",id," ",j," ",s," ",r,"\n");
  od;
  Print("ALLDONE ",Length(rows),"\n");
end;;
