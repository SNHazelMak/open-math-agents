# Base-2 logs. Search backwards along R -> P -> X -> Y, with Y minimal.
# All cuts are necessary, not sufficient. No group database required.
SizeScreen([220,40]);;
T2RankBound := function(m,w)
  local h;
  h:=0;
  while w*2^h<m do h:=h+1; od;
  return h;
end;;

# Lists of nonincreasing exponents of length k bounded by e and sum <= b.
T2Tails := function(k,e,b)
  local out,i,l;
  if k=0 then return [[]]; fi;
  out:=[];
  for i in [1..Minimum(e,b-k+1)] do
    for l in T2Tails(k-1,i,b-i) do Add(out,Concatenation([i],l)); od;
  od;
  return out;
end;;

# Row for G with log |F_A(G)| <= cap, log |G| >= q.
# delta is either 0 (no abelian factor) or an upper bound on the positive count.
T2Rows := function(q,e,a,cap)
  local rows,r,tail,z,n,l,d,dmax,delta,g,b,t,v,ub,c3,m,s,recG,ex;
  rows:=[];
  for r in [2..QuoInt(cap-e+3,3)] do
    for tail in T2Tails(r-1,e,cap-e) do
      if r=2 and tail[1]>a then continue; fi;
      z:=Concatenation([e],tail);
      n:=Sum(z); l:=Sum(z,x->Minimum(a,x));
      g:=0; if r=2 and a=1 then g:=1; fi;
      for d in [3..cap] do
        if e+(d-1)*r+l>cap then break; fi;
        dmax:=Minimum(d-2,Length(Set(tail)));
        if r=2 or (d=3 and r=3) then dmax:=0; fi;
        for delta in Set([0,dmax]) do
          m:=d*r;
          if delta>0 and 1 in tail then m:=m-d; fi;
          # t >= n-delta + sum(b) + (r-1)(d-1).
          for b in T2Tails(d-1,e,cap-l-g-n+delta-(r-1)*(d-1)) do
            t:=n-delta+Sum(b,i->Sum(z,j->Minimum(i,j)));
            if l+g+t>cap then continue; fi;
            for v in Concatenation([0],[2..cap-l-g-t]) do
              if (r=2 and v<5) or (r=3 and v<2) then continue; fi;
              ub:=infinity; c3:=infinity;
              if v=0 then
                ub:=n+b[1]+Sum(b); c3:=ub;
              elif b[1]<e then
                ub:=n+1+v*(v-1)/2+b[1]+Sum(b);
                c3:=n+2*b[1]+Sum(b)+Sum([1..d-1],i->i*b[i]);
              fi;
              if ub<q then continue; fi;
              ex:=0; if c3<q then ex:=2; fi;
              s:=1;
              if a=1 then s:=r; fi;
              if delta>0 then s:=d+r-2; fi;
              recG:=rec(r:=r,d:=d,g:=g,m:=m,ex:=ex,v:=v,ub:=ub,
                        price:=l+t+v,rebate:=n-l-s,
                        controls:=r=2 and (d=3 or tail[1]=1));
              Add(rows,recG);
            od;
          od;
        od;
      od;
    od;
  od;
  return rows;
end;;

# Given cap on successor X, find a cap on G. X=fail means the minimum Y
# has no additional constraints. Return 0 if the edge is impossible.
T2Cap := function(q,G,X,cap)
  local h,g;
  g:=G.g;
  if X<>fail then
    h:=T2RankBound(G.m,X.r-1);
    if X.r<=3 and X.v<h+Maximum(0,G.m-(X.r-1)*X.d)+G.ex then return 0; fi;
    if G.controls then g:=Maximum(g,h); fi;
  fi;
  if G.price+g>cap then return 0; fi;
  return Minimum(G.ub,cap+G.rebate-g);
end;;

T2Sweep := function(q)
  local count,e,a,cache,rows,X,P,R,cx,cp,cr;
  count:=[0,0,0];
  for e in [3..q] do
    for a in [1..e-1] do
      cache:=[];
      rows:=function(cap)
        if not IsBound(cache[cap]) then cache[cap]:=T2Rows(q,e,a,cap); fi;
        return cache[cap];
      end;
      for X in rows(q) do
        if X.v=0 then continue; fi;
        cx:=T2Cap(q,X,fail,q);
        if cx<q then continue; fi;
        count[1]:=count[1]+1;
        for P in rows(cx) do
          cp:=T2Cap(q,P,X,cx);
          if cp<q then continue; fi;
          count[2]:=count[2]+1;
          for R in rows(cp) do
            cr:=T2Cap(q,R,P,cp);
            if cr<q then continue; fi;
            count[3]:=count[3]+1;
          od;
        od;
      od;
    od;
  od;
  Print("q=",q,"; admitted 1-, 2-, 3-edge lists: ",count,"\n");
  if (q<22 and count[3]<>0) or (q=22 and count[3]=0) then
    Error("unexpected frontier");
  fi;
end;;
for q in [17..22] do T2Sweep(q); od;
Print("T2 ARITHMETIC PASS\n");
QUIT;
