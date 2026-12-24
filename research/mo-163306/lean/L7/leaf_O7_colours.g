SizeScreen([4000,24]);;

# The distinct-colour visibility masks of section 4d. An exterior
# map is given by its two columns. Keep every realizable mask,
# collapsing choices that have the same point count on all lines.
Colours7:=function()
  local R,o,E,Z,d,p,q,r,V,M,vis,pr,rows,arr,a,b,i,st,sets,cs,cnt,L,MS,v,j,c;
  R:=AsList(GF(2)^4);E:=IdentityMat(4,GF(2));o:=Zero(E[1]);
  Z:=[E[1],E[2],E[1]+E[2]];st:=[0,0,0,0];MS:=[];
  for p in Concatenation(Z,[E[3]]) do
    M:=[];
    for a in R do for b in R do
      V:=[a,b,a+b];vis:=Filtered([1..3],i->V[i] in [o,p,Z[i],p+Z[i]]);
      st[1]:=st[1]+1;
      if p in Z and Position(Z,p) in vis then
        st[2]:=st[2]+1;
        Assert(0,Length(vis) in [1,3]);
        if Length(vis)=3 then
          Assert(0,ForAll(V,d->d in [o,p]) or ForAll([1..3],i->V[i]+Z[i] in [o,p]));
        fi;
      fi;
      AddSet(M,vis);
    od;od;
    Add(MS,M);
  od;
  # Treat colour 1 as parity in the first two rows; 4 in the last.
  for pr in [[1,3],[1,4],[4,4]] do
    L:=[1..pr[2]];rows:=List(L,i->MS[i]);rows[pr[1]]:=[[1..3]];
    for arr in Cartesian(rows) do
      if not ForAll([1..3],i->i in arr[i]) then continue;fi;
      if pr[2]=4 and not ForAny(Difference([1..3],[pr[1]]),i->Length(arr[i])=3) then continue;fi;
      st[3]:=st[3]+1;
      sets:=List([1..3],i->Filtered(L,j->i in arr[j]));
      cnt:=List(sets,Length);
      if Length(Set(cnt))>1 or Length(Set(sets,s->IsSubset(s,[1..3])))>1 then continue;fi;
      st[4]:=st[4]+1;
      Assert(0,ForAll(sets,s->IsSubset(s,[1..3])));
    od;
  od;
  Print("distinct [maps, matching, masks, uniform] ",st,"\n");
end;;

# The unique-point comparisons of sections 4b and 4c.
Pair7:=function()
  local R,E,o,s,t,z,l,d,a,b,Y,Yg,W,Z,p,planes,orb,h,bits,st,g,v,H;
  E:=IdentityMat(5,GF(2));o:=Zero(E[1]);R:=AsList(VectorSpace(GF(2),E{[1..4]}));
  W:=AsList(GF(2)^5);Z:=[o,E[1],E[2],E[1]+E[2]];l:=E[3];st:=[0,0,0,0];
  for a in Difference(R,[o]) do
    for b in Difference(R,[o,a]) do
      Y:=[o,a,b,a+b];
      if l in Y then continue;fi;
      for bits in AsList(GF(2)^2) do
        st[1]:=st[1]+1;
        Assert(0,RankMat([a+bits[1]*l,b+bits[2]*l])=2);
      od;
    od;
  od;
  planes:=Set(Combinations(Difference(W,[o]),2),p->Set([o,p[1],p[2],p[1]+p[2]]));
  for Y in planes do
    st[2]:=st[2]+1;
    orb:=Set(Z,g->Set(Y,d->d+d[5]*g));
    if Length(orb)=1 then Assert(0,IsSubset(R,Y));fi;
    if Length(orb)=2 then
      st[3]:=st[3]+1;
      H:=Intersection(orb);
      Assert(0,Size(H)=2 and IsSubset(Z,H) and H=Intersection(Y,R));
    fi;
    if Length(orb)=4 then st[4]:=st[4]+1;fi;
  od;
  Print("pair [rank tests, planes, swapped, full orbit] ",st,"\n");
end;;
Colours7();Pair7();
QUIT;
