SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Tests 1--4, evaluated directly on a group and the distinguished J.
CheckSMScalar := function(xs,js,lam)
  local s,del,trip,pairs,ds,chi,beta,rows,jrows,ker,i,br,rank;
  s:=v->lam(v^2);
  del:=x->List(js,j->s(Comm(x,j)));
  trip:=x->Concatenation(List(js,j->List(js,k->lam(Comm(Comm(x,j),k)))));
  rank:=vs->RankMat(vs*One(GF(2)));
  pairs:=List(xs,x->Concatenation(del(x),trip(x)));
  ds:=List(xs,del);
  if rank(pairs)<>1 or rank(ds)<>1 then return false; fi;
  chi:=First(ds,r->Sum(r)>0);
  br:=Concatenation(List(xs,x->List(js,j->Comm(x,j))));
  i:=First(br,v->s(v)=1);
  ker:=List(br,v->v*i^s(v));
  jrows:=List(ker,v->List(js,j->lam(Comm(v,j))));
  if rank(jrows)<>1 or rank(Concatenation(jrows,[chi]))<>1 then return false; fi;
  beta:=List(xs,x->List(xs,y->s(Comm(x,y))));
  rows:=List(ker,v->List(xs,x->lam(Comm(v,x))));
  if rank(beta)<>2 or rank(Concatenation(rows,beta))<>2 then return false; fi;
  return ForAny(js,j->ForAny(js,k->ForAny(xs,x->lam(Comm(Comm(j,k),x))=1)));
end;;

# Synthetic split actions. In the large-index control an extra D16 factor
# shares its central involution with y_q and r is sent to r*u by t.
CheckSMModel:=function(a,d,t1,large)
  local A,bs,p,q,u,z,r,s,c,gg,hh,tt,ll,mk,acts,P,emb,base,g,h,t,l,
        js,ns,ys,rs,b,xs,fn,ans,all,chars,v,S0,N,J,y,
        phi,K,Q,ee,kk,idx,odd,zz;
  A:=AbelianGroup([8,8,2,2,2,4]);
  bs:=GeneratorsOfGroup(A);
  p:=bs[1]; q:=bs[2]; u:=bs[3]; z:=bs[4]; r:=bs[5]; s:=bs[6]; c:=q*s;
  mk:=function(pp,qq,uu,rr,cc)
    return GroupHomomorphismByImages(A,A,bs,[pp,qq,uu,z,rr,cc/qq]);
  end;
  gg:=mk(p^3*u,q*u,u,r,c);
  hh:=mk(p*u,q^3*u,u,r,c);
  tt:=mk(p^(1+2*a)*q^2*u^t1,q^(1+2*d)*p^2*u^(1-t1),u*z,r*u^large,c);
  ll:=mk(p,q,u,r,c^-1);
  acts:=[gg,hh,tt,ll];
  P:=SemidirectProduct(Group(acts),A);
  emb:=Embedding(P,1); base:=Embedding(P,2);
  g:=Image(emb,gg); h:=Image(emb,hh); t:=Image(emb,tt); l:=Image(emb,ll);
  p:=Image(base,p); q:=Image(base,q); u:=Image(base,u); z:=Image(base,z);
  r:=Image(base,r); c:=Image(base,c);
  js:=[g,h,t,p^2,q^2,u,z];
  if large=1 then Append(js,[l,c]); fi;
  ns:=Concatenation(js,[r]);
  J:=Group(js); N:=Group(ns);
  ys:=[p^4,q^4,z];
  chars:=Tuples([0,1],3);
  rs:=List(chars,v->ys[1]^v[1]*ys[2]^v[2]*ys[3]^v[3]);
  phi:=FrattiniSubgroup; K:=x->phi(phi(x)); Q:=x->CommutatorSubgroup(phi(x),x);
  S0:=CommutatorSubgroup(phi(J),N);
  if large=1 and S0<>Group(q^4,z) then Error("S0"); fi;
  if large=1 and ClosureGroup(K(N),Q(N))<>S0 then Error("S"); fi;
  ans:=[];
  for b in [p,q,p*q] do
    if Comm(b,Comm(g,t))<>Comm(b,Comm(h,t)) then Error("Z"); fi;
    if Order(Group(Comm(b,Comm(g,t)),Comm(b,t^2)))<>4 then Error("pencil"); fi;
    xs:=Concatenation(ns,[b]);
    if NilpotencyClassOfGroup(Group(xs))<>3 then Error("class"); fi;
    if large=1 then
      all:=[];
      for v in chars do
        fn:=x->(v*chars[Position(rs,x)]) mod 2;
        if CheckSMScalar(xs,js,fn) then Add(all,ShallowCopy(v)); fi;
      od;
      Add(ans,all);
    else
      if ClosureGroup(phi(Group(xs)),Group(ys))<>
           ClosureGroup(phi(N),Group(p^2,q^2,u,z)) then Error("first layer"); fi;
      odd:=Group(g,h,t^2,p^2,q^2,u,z,r);
      for y in [One(P),p^4,q^4,p^4*q^4*z] do
        zz:=Group(y);
        ee:=ClosureGroup(zz,Group(List(GeneratorsOfGroup(odd),x->Comm(b,x)^2)));
        idx:=Index(ee,zz);
        if b=p then kk:=Group(p^4);
        elif b=q then kk:=Group(q^4);
        else kk:=Group(p^4,q^4); fi;
        if idx<>Index(ClosureGroup(zz,kk),zz) then Error("square restriction"); fi;
      od;
    fi;
  od;
  if large=1 and (ans[1]<>[] or ans[2]<>[[1,0,0]]) then Error("scalar",ans); fi;
  return ans;
end;;

for bitsSM in Tuples([0,1],4) do
  outSM:=CallFuncList(CheckSMModel,bitsSM);
od;
Print("Split controls: 8 small-index, 8 large-index actions passed\n");

CheckSMField:=function()
  local A,bs,p,q,u,z,r,s,c,gg,hh,tt,ll,mk,P,emb,base,g,h,t,l,
        js,ns,ys,rs,b,xs,fn,ans,all,chars,v,N,J,S,phi,pairs,rows,
        del,trip,imgs,fr,rank,act;
  A:=AbelianGroup([8,8,2,2,2,4]);
  bs:=GeneratorsOfGroup(A);
  p:=bs[1]; q:=bs[2]; u:=bs[3]; z:=bs[4]; r:=bs[5]; s:=bs[6]; c:=q*s;
  mk:=function(pp,qq,uu,rr,cc)
    return GroupHomomorphismByImages(A,A,bs,[pp,qq,uu,z,rr,cc/qq]);
  end;
  gg:=mk(p*q^2,q^3*p^2,u,r,c);
  hh:=mk(p^3,q^3,u,r,c);
  # The Frobenius fixes p and sends q to p+q.
  tt:=mk(p^3,q^3*p^2,u*z,r*u,c);
  ll:=mk(p,q,u,r,c^-1);
  P:=SemidirectProduct(Group(gg,hh,tt,ll),A);
  emb:=Embedding(P,1); base:=Embedding(P,2);
  g:=Image(emb,gg); h:=Image(emb,hh); t:=Image(emb,tt); l:=Image(emb,ll);
  p:=Image(base,p); q:=Image(base,q); u:=Image(base,u); z:=Image(base,z);
  r:=Image(base,r); c:=Image(base,c);
  js:=[g,h,t,p^2,q^2,u,z,l,c];
  ns:=Concatenation(js,[r]); J:=Group(js); N:=Group(ns);
  ys:=[p^4,q^4,z];
  chars:=Tuples([0,1],3);
  rs:=List(chars,v->ys[1]^v[1]*ys[2]^v[2]*ys[3]^v[3]);
  phi:=FrattiniSubgroup;
  S:=ClosureGroup(phi(phi(N)),CommutatorSubgroup(phi(N),N));
  if S<>Group(q^4,z) or CommutatorSubgroup(phi(J),N)<>S then Error("base"); fi;
  rank:=vs->RankMat(vs*One(GF(2)));
  ans:=[];
  for b in [p,q,p*q] do
    xs:=Concatenation(ns,[b]); all:=[];
    if Comm(b,g^2)<>b^4 then Error("field square"); fi;
    if b=p then fr:=p; elif b=q then fr:=p*q; else fr:=q; fi;
    if Comm(b,Comm(g,t))<>fr^4 then Error("Frobenius"); fi;
    for v in chars do
      fn:=x->(v*chars[Position(rs,x)]) mod 2;
      del:=x->List(js,j->fn(Comm(x,j)^2));
      trip:=x->Concatenation(List(js,j->List(js,k->fn(Comm(Comm(x,j),k)))));
      pairs:=List(xs,x->Concatenation(del(x),trip(x)));
      if rank(pairs)<>1 or rank(List(xs,del))<>1 then continue; fi;
      if ForAny(js,j->ForAny(js,k->ForAny(xs,x->fn(Comm(Comm(j,k),x))=1))) then continue; fi;
      if ForAny(js,j->ForAny(xs,x->fn(Comm(j^2,x))=1)) then Add(all,v); fi;
    od;
    Add(ans,all);
  od;
  if ans[1]<>[] or ans[3]<>[[1,0,0]] then Error("field counts",ans); fi;
  Print("Field [fixed, killed, surviving] scalar counts: ",List(ans,Length),"\n");
end;;
CheckSMField();

CheckSMPlanes:=function()
  local v,e,s,t,cols,columns,d,counts,m,vec,ds,ker,z,c,w,C,B,b,T,F;
  # Rank (2,1): the weak double is an involution independent of 2T.
  B:=AbelianGroup([8,4,4]); b:=GeneratorsOfGroup(B);
  T:=Group(b[1]^2,b[2]^2,b[3]);
  if Group(Filtered(AsList(B),x->Order(x)<=2))<>ClosureGroup(FrattiniSubgroup(T),b[2]^2)
    then Error("weak double"); fi;
  vec:=Tuples([0,1],3); z:=[0,0,0]; counts:=[0,0,0,0];
  for e in vec do for s in vec do for t in vec do
    if s=z and e=z then continue; fi;
    cols:=[Concatenation(e,z),Concatenation(s,z),Concatenation(z,s),Concatenation(t,e)];
    d:=RankMat(cols*One(GF(2)));
    if d<2 or (RankMat([e,s]*One(GF(2)))=2 and d<>4) then Error("rank"); fi;
    counts[d]:=counts[d]+1;
  od; od; od;
  Print("Map ranks in (11): ",counts,"\n");
end;;
CheckSMPlanes();

CheckSMSmall:=function()
  local n,i,G,N,J,W,C,K,Q,S,R,phi,b,g,v,old,new,x,y,cnt,bys,D,T4,gs,
        rankcnt,zy,imgs,comm,ys,cy;
  phi:=FrattiniSubgroup;
  K:=x->phi(phi(x)); Q:=x->CommutatorSubgroup(phi(x),x);
  cnt:=[0,0,0,0,0,0,0];
  rankcnt:=[0,0,0,0];
  T4:=A->Subgroup(A,Filtered(AsList(A),x->Order(x)<=4));
  for n in [16,32,64,128] do
    for i in [1..NumberSmallGroups(n)] do
      if (n=64 and i mod 7<>1) or (n=128 and i mod 157<>1) then continue; fi;
      G:=SmallGroup(n,i);
      R:=Centre(G);
      if IsAbelian(G) or not IsElementaryAbelian(R) then continue; fi;
      if not IsSubgroup(R,K(G)) or not IsSubgroup(R,Q(G)) or not IsAbelian(phi(G)) then continue; fi;
      gs:=GeneratorsOfGroup(G);
      for x in AsList(G) do for y in gs do
        if (x*y)^4<>x^4*y^4*Comm(x,y)^2 or (x*y^2)^4<>x^4 then Error("fourth"); fi;
        cnt[5]:=cnt[5]+1;
      od; od;
      for D in Filtered(NormalSubgroups(G),X->Index(G,X)=4 and IsCyclic(G/X)) do
        x:=First(gs,y->not y^2 in D);
        cnt[6]:=cnt[6]+1;
        if ForAll(AsList(G),y->y^2 in D or Order(y)>4) then
          if T4(G)<>ClosureGroup(T4(D),x^2) then Error("even fourth torsion"); fi;
          cnt[7]:=cnt[7]+1;
        fi;
      od;
      for N in MaximalSubgroupClassReps(G) do
        b:=First(GeneratorsOfGroup(G),x->not x in N);
        S:=ClosureGroup(K(N),Q(N));
        bys:=List(GeneratorsOfGroup(N),x->Comm(b,x)^2);
        old:=List(bys,v->RightCoset(S,v));
        for g in GeneratorsOfGroup(N) do
          new:=List(GeneratorsOfGroup(N),x->RightCoset(S,Comm(b*g,x)^2));
          if old<>new then Error("change of lift"); fi;
        od;
        cnt[1]:=cnt[1]+1;
        if ForAny(bys,x->not x in S) then cnt[2]:=cnt[2]+1; fi;
        for J in Concatenation([N],MaximalSubgroupClassReps(N)) do
          if not IsNormal(G,J) then continue; fi;
          C:=Centre(J);
          zy:=Intersection(C,ClosureGroup(phi(G),R));
          ys:=[];
          for y in AsList(zy) do
            imgs:=Subgroup(G,List(gs,x->Comm(y,x)));
            comm:=Set(AsList(G),x->Comm(y,x));
            if not IsSubgroup(R,imgs) or Set(AsList(imgs))<>comm then Error("rank enumeration"); fi;
            rankcnt[1]:=rankcnt[1]+1;
            if Size(imgs)<=2 then Add(ys,y); fi;
            if Size(imgs)=2 then
              rankcnt[2]:=rankcnt[2]+1;
              if Order(y)=2 and not IsSubgroup(K(G),imgs) then rankcnt[3]:=rankcnt[3]+1; fi;
            fi;
          od;
          cy:=Centralizer(G,Subgroup(C,ys));
          if IsSubgroup(cy,N) and not b in cy then
            if cy<>N then Error("rank recovery"); fi;
            rankcnt[4]:=rankcnt[4]+1;
          fi;
          W:=Subgroup(C,Filtered(AsList(C),x->Order(x)<=2));
          if not IsSubgroup(Centralizer(G,W),N) or IsSubgroup(Centralizer(G,W),G) then continue; fi;
          if Centralizer(G,W)<>N then Error("recovery"); fi;
          cnt[3]:=cnt[3]+1;
          if Size(CommutatorSubgroup(phi(J),G))>
             Size(CommutatorSubgroup(phi(J),N)) then cnt[4]:=cnt[4]+1; fi;
        od;
      od;
    od;
  od;
  Print("SmallGroups [lift checks, nonzero, recoveries, Phi growth, fourth checks, C4 markings, even only] = ",cnt,"\n");
  Print("Rank set [elements, rank one, involution outside K, recoveries] = ",rankcnt,"\n");
end;;
CheckSMSmall();

# Exhaust the matrices (18) for the three similarity types, and
# include a possible z outside the two-dimensional square image.
CheckSMZero:=function()
  local f,V,vs,I2,L,M,A,D,k,j,ss,rr,z,Z,Delta,
        v,n,lam,mat,rows,pair,ints,zero2,coord,ff;
  f:=GF(2); ff:=One(f);
  V:=AsList(f^2); zero2:=Zero(f^2); vs:=Filtered(V,x->x<>zero2);
  I2:=IdentityMat(2,f);
  Z:=[[1,0],[0,1],[0,0]]*ff;
  coord:=x->Concatenation(x,[Zero(f)]);
  ints:=[];
  for pair in [[[0,1],[0,0]],[[0,0],[0,1]],[[0,1],[1,1]]] do
    n:=0;
    L:=pair*ff; M:=L+TraceMat(L)*I2;
    for A in Tuples(V,2) do for k in AsList(f) do
      D:=A+k*I2;
      for j in AsList(f) do for z in Concatenation(List(vs,coord),[[0,0,1]*ff]) do
        for ss in V do
          if Z*(D*M+L*A+j*I2)<>List(z,x->x*ss) then continue; fi;
          for rr in V do
            Delta:=Z*D*A+List(z,x->x*rr);
            if RankMat(Delta)<>2 or RankMat(Delta+Z)<>2 then continue; fi;
            n:=n+1;
            if z[3]<>Zero(f) or ss=zero2 or TraceMat(A)+k<>ff then Error("zero normal form"); fi;
            if M=L and j=Zero(f) and k=Zero(f) then Error("no derived action"); fi;
            if RankMat([z{[1,2]},L*z{[1,2]}])>1 then Error("z not eigen"); fi;
            for v in vs do
              rows:=[Concatenation(v,[Zero(f)]),Concatenation(M*v,[ss*v]),Concatenation(A*v,[rr*v])];
              if DeterminantMat(rows)<>ss*v then Error("first determinant"); fi;
              lam:=[v[2],v[1],Zero(f)];
              mat:=List(rows,function(x)
                local a;
                a:=x{[1,2]};
                return [lam*(Z*a),lam*(Z*L*a),lam*(Z*D*a+x[3]*z)];
              end);
              if mat<>TransposedMat(mat) or DeterminantMat(mat)<>lam*(Z*L*v) then Error("second determinant"); fi;
            od;
          od;
        od;
      od; od;
    od; od;
    Add(ints,n);
  od;
  if ints<>[8,16,0] then Error("matrix counts",ints); fi;
  Print("Zero-doubling (18) [nil, split, field] = ",ints,"\n");
end;;
CheckSMZero();

CheckSMBinary:=function()
  local f,vs,ones,Z0,Z1,y,z,r,act,chars,rows,num;
  f:=GF(2); vs:=AsList(f^3); ones:=One(f); num:=0;
  y:=[1,0,0]*ones; z:=[0,1,0]*ones; r:=[0,0,1]*ones;
  for Z0 in vs do for Z1 in vs do
    if RankMat([Z0,Z1])<>2 then continue; fi;
    for chars in [[[1,0]],[[1,1]],[[1,0],[0,1]]] do
      rows:=List(chars,function(x)
        local c,e;
        c:=x[1]*ones; e:=x[2]*ones;
        return [c*y,c*z+e*Z0,c*r+e*Z1];
      end);
      act:=TransposedMat(Concatenation(List(rows,TransposedMat)));
      if RankMat(act)>1 then continue; fi;
      if chars<>[[1,1]] or not Z0+z in [Zero(y),y] or not Z1+r in [Zero(y),y] then Error("binary image"); fi;
      num:=num+1;
    od;
  od; od;
  if num<>4 then Error("binary count",num); fi;
  Print("Binary (17) rank-one restrictions = ",num,"\n");
end;;
CheckSMBinary();

CheckSMElementary:=function()
  local f,vs,zero,z,y,p,q,sg,sh,n0,n1,m0,m1,r0,r1,bits,
        del,cross,ans,one;
  f:=GF(2); vs:=AsList(f^3); zero:=Zero(f^3); one:=One(f); ans:=0;
  z:=[1,0,0]*one;
  for y in [z,[0,1,0]*one] do for p in vs do
    for bits in Tuples(AsList(f),8) do
      sg:=bits[1]; sh:=bits[2]; n0:=bits[3]; n1:=bits[4];
      m0:=bits[5]; m1:=bits[6]; r0:=bits[7]; r1:=bits[8];
      q:=n1*y;
      if n0*y<>sh*z then continue; fi;
      cross:=[m0*y+sg*z,p+m1*y];
      del:=[n0*p+m0*q+r0*z,n1*p+m1*q+r1*z];
      if RankMat(cross)=1 or RankMat(del)<>2 or RankMat(del+cross)<>2 then continue; fi;
      if y<>z or p in [zero,z] or n0<>one or cross[1]<>z or del[2]+n1*del[1]<>z then
        Error("elementary zero-doubling");
      fi;
      ans:=ans+1;
    od;
  od; od;
  if ans=0 then Error("no controls"); fi;
  Print("Elementary zero-doubling normalized input rows = ",ans,"\n");
end;;
CheckSMElementary();

CheckSMOblique:=function()
  local f,V,vs,m,y,t,cross,tensor,i,n;
  f:=GF(2); V:=AsList(f^2);
  vs:=List(V,x->Concatenation(x,[Zero(f)]));
  t:=[0,0,1]*One(f); n:=0;
  tensor:=function(x,y) return Concatenation(List(x,a->a*y)); end;
  for m in Tuples(vs,2) do for y in Tuples(vs,2) do
    cross:=List([1,2],i->tensor(m[i],t)+tensor(t,y[i]));
    if RankMat(cross)<>RankMat(List([1,2],i->Concatenation(m[i],y[i]))) then
      Error("oblique cross dimension");
    fi;
    n:=n+1;
  od; od;
  Print("Oblique cross-dimension checks = ",n,"\n");
end;;
CheckSMOblique();
QUIT;
