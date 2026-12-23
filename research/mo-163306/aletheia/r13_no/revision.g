SizeScreen([4000,24]);;

# Normalise the first generator relative to E = span(e1,...,e4).
# The second generator is arbitrary on a complement of im(p).
Actions13R:=function()
  local k,w,e,n,src,p,free,vals,q,i,r,l,s,a,b,c,d,h,t,g,m;
  k:=GF(2); w:=IdentityMat(5,k); e:=Elements(VectorSpace(k,w{[1..4]}));
  n:=[0,0,0,0,0,0]; t:=w[5];
  for src in [[2],[5,3],[3,4]] do
    r:=Length(src); p:=NullMat(5,5,k); free:=[r+1..5];
    for i in [1..r] do p[src[i]]:=w[i]; od;
    for vals in Tuples(e,5-r) do
      q:=NullMat(5,5,k);
      for i in free do q[i]:=vals[i-r]; od;
      for i in [1..r] do q[i]:=q[src[i]]*p; od;
      if p*q<>q*p or not IsZero(q*q) or RankMat(q)<>r then continue; fi;
      g:=[p,q,p+q+p*q];
      if RankMat(g[3])<>r or ForAny(g,x->IsZero(x{[1..4]})) then continue; fi;
      l:=RankMat(Concatenation(g)); if l<2 then continue; fi;
      s:=RankMat(Concatenation(List(g,x->x{[1..4]})));
      if not IsZero(p*q) then
        if l<>3 or r<>2 then Error("regular rank"); fi;
        if not IsZero((p*q){[1..4]}) then
          if s<>3 then Error("top in E"); fi;
          n[1]:=n[1]+1;
        else
          a:=t*p; b:=t*q; h:=a*q;
          if s<>1 or b*p<>h or IsZero(h) or RankMat([t,a,b,h])<>4 then Error("socle"); fi;
          c:=First(e,x->IsZero(x*p) and IsZero(x*q) and RankMat([a,b,h,x])=4);
          if c=fail then Error("fixed complement"); fi;
          n[2]:=n[2]+1;
        fi;
      else
        if s<>2 then Error("plane"); fi;
        if l=2 then
          n[2+r]:=n[2+r]+1;
        else
          if l<>3 or r<>2 or Number(g,x->RankMat(Concatenation(x,p{[1..4]},q{[1..4]}))=2)<>1 then Error("outside"); fi;
          for d in e do
            m:=List(g,x->d*x);
            if not ForAll(m,IsZero) and (ForAny(m,IsZero) or Length(Set(m))<>3) then Error("row8"); fi;
          od;
          n[5]:=n[5]+1;
        fi;
      fi;
      n[6]:=n[6]+1;
    od;
  od;
  Print("normalised O2 pairs (top, regular, rank1, rank2, outside, total) ",n,"\n");
end;;

# Independent scalar tests suffice for a table with vector-valued entries.
Table13R:=function()
  local k,w,u,v,t,a,b,h,c,m,vec,i,j,g,s,n,z,q,l,basis;
  k:=GF(2); w:=IdentityMat(5,k); z:=Zero(k); n:=0;
  t:=w[1]; a:=w[2]; b:=w[3]; h:=w[4]; c:=w[5];
  for vec in Elements(k^10) do
    m:=NullMat(5,5,k);
    for i in [2..5] do for j in [1..i-1] do
      m[i][j]:=vec[(i-2)*(i-1)/2+j]; m[j][i]:=m[i][j];
    od; od;
    for basis in [[a,b],[b,a]] do
      u:=basis[1]; v:=basis[2]; g:=[t+u,u,v+h,h,c];
      s:=g*m*TransposedMat(g)+[t,u,v,h,c]*m*TransposedMat([t,u,v,h,c]);
      if [s[2][3],s[4][1],s[2][5],s[3][5],s[4][5],s[2][4],s[3][4],s[2][1],s[3][1],s[5][1]]
         <>[u*m*h,u*m*h,z,h*m*c,z,z,z,z,a*m*b+h*m*t+u*m*h,u*m*c] then Error("table"); fi;
      for q in Elements(k^3) do
        l:=x->x{[2..4]}*q+Sum([2..4],i->Sum([2..i-1],j->x[i]*x[j]*m[i][j]));
        if l(v+h)+l(v)<>l(h)+v*m*h then Error("polar"); fi;
      od;
      n:=n+1;
    od;
  od;
  Print("regular scalar rows ",n," (eight refinements each)\n");
end;;

Planes13R:=function()
  local k,p,v,n,m,r,c,a,b,u,w;
  k:=GF(2); p:=Elements(k^2); v:=Filtered(p,x->not IsZero(x)); n:=[0,0,0,0,0];
  for m in [2..5] do
    c:=Elements(k^(m-1));
    for a in Tuples(c,2) do for b in Tuples(c,2) do
      if RankMat(Concatenation(a,b))<>m-1 then continue; fi;
      r:=List(v,x->RankMat([x*a,x*b]));
      if m>2 and RankMat(a)=1 and Length(Set(r))=1 then Error("uniform"); fi;
      if m=2 and RankMat(Concatenation(TransposedMat(a),TransposedMat(b)))<2 and Number(r,x->x=0)<>1 then Error("radical"); fi;
      if IsZero(a) and m>3 then Error("spanning"); fi;
      n[m-1]:=n[m-1]+1;
    od; od;
  od;
  # A mixed scalar form vanishing on a hyperplane must separate as a tensor.
  for a in Elements(k^4) do for b in Elements(k^4) do
    if IsZero(a) or RankMat([a,b])<>2 then continue; fi;
    w:=TransposedMat([a])*[b]+TransposedMat([b])*[a];
    if not IsZero(w{[1,2]}{[1,2]}) then continue; fi;
    u:=w{[1,2]}{[3,4]};
    if IsZero(u) then
      if not IsZero(a{[1,2]}) or not IsZero(b{[1,2]}) then Error("missing mixed block"); fi;
      continue;
    fi;
    if RankMat(u)<>1 then Error("wedge"); fi;
    if IsZero(a{[1,2]}) then
      if RankMat(Concatenation(u,[a{[3,4]}]))<>1 then Error("short"); fi;
    elif RankMat(Concatenation(TransposedMat(u),[a{[1,2]}]))<>1 then Error("long"); fi;
    n[5]:=n[5]+1;
  od; od;
  Print("O1 spanning pairs m=2..5 and O2 short wedge tests ",n,"\n");
end;;
Actions13R();
Table13R();
Planes13R();
Print("DONE revision\n");
QUIT;
