SizeScreen([4000,24]);;
Forms13:=function()
  local k,p,v,n,z,a,b,q,s,u,w,i,j,c,r,x,y,l,quad,rows,m,t,h,d,scalar,vecs,g,f,rank4,rank1;
  k:=GF(2); p:=Elements(k^2); v:=Filtered(p,x->not IsZero(x));
  rank4:=function(a,b) return RankMat([a,b])=2; end;
  # n=2: R(G) on a scalar pencil; n=3: the two cross blocks;
  # n=4: one axis plus an independent two-dimensional projection.
  n:=[0,0,0,0,0,0,0];
  for a in p do for b in p do
    if not (IsZero(a) and IsZero(b)) and not rank4(a,b) then
      if Number(v,w->IsZero(w*a) and IsZero(w*b))<>1 then Error("pencil"); fi;
      n[1]:=n[1]+1;
    fi;
    for q in v do
      r:=2*Number([b,b+q],x->rank4(a,x));
      s:=Number(p,x->rank4(x,q));
      if s<>2 or (r=s and not rank4(a,q)) then Error("three"); fi;
      n[2]:=n[2]+1;
      if r=s then
        # basis h1,h2,d,t. Images in coordinates alpha,beta,f.
        for w in Elements(k^4) do
          h:=w{[1,2]}; d:=w[3]; t:=w[4];
          rows:=[[d*a[1]+t*b[1],t*q[1],Zero(k)],
                 [d*a[2]+t*b[2],t*q[2],Zero(k)],
                 [h*a,Zero(k),t],[h*b,h*q,d]]*One(k);
          if not IsZero(d) or not IsZero(t) then
            if RankMat(rows)<2 then Error("outside plane"); fi;
          elif not IsZero(h) and RankMat(rows)=1 and not IsZero(h*q) then
            if not IsZero(h*a) then Error("distinguished vector"); fi;
            n[3]:=n[3]+1;
          fi;
        od;
      fi;
      for s in v do
        if not rank4(q,s) then continue; fi;
        r:=2*Number(p,x->rank4(a,b+x[1]*q+x[2]*s));
        if r=6 then Error("four"); fi;
        n[4]:=n[4]+1;
      od;
    od;
  od; od;
  # A map v -> l_v times epsilon_v p_v must be zero if linear.
  for m in Cartesian(p,p) do
    for t in Tuples([Zero(k),One(k)],3) do
      rows:=List([1..3],i->TransposedMat([v[i]{[2,1]}])*[t[i]*(v[i]*m)]);
      if IsZero(Sum(rows)) and not ForAll(rows,IsZero) then Error("tensor"); fi;
      n[5]:=n[5]+1;
    od;
  od;
  # Moving socle in the order-eight quotient, including a zero projection
  # on one line as a negative test of the alternating restriction.
  for m in Cartesian(p,p) do
    if not ForAll(v,x->IsZero(x*m*x)) then continue; fi;
    if not IsZero(m) and RankMat(m)<>2 then Error("moving"); fi;
    n[6]:=n[6]+1;
  od;
  for a in v do for b in v do
    if a=b then continue; fi;
    for i in [Zero(k),One(k)] do
      g:=[[Zero(k),Zero(k),a[1],b[1]],[Zero(k),Zero(k),a[2],b[2]],
          [a[1],a[2],Zero(k),i],[b[1],b[2],i,Zero(k)]]*One(k);
      if RankMat(g)<>4 then Error("mixed"); fi;
      n[7]:=n[7]+1;
    od;
  od; od;
  Print("pencil, three, distinguished, four, tensor, moving, mixed: ",n,"\n");
end;;
Forms13();
Print("DONE forms\n");
QUIT;
