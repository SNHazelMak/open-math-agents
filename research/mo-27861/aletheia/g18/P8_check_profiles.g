Read("../g15/P4_core.g");
SizeScreen([500,100]);;
Lg:=x->LogInt(x,2);;
P8Profiles:=function(m)
  local o,z,n,e,r,w,k,d,c,u,v,t,h,x,hw,profiles,l,sy,j,a,rank,cs,y;
  o:=11-m; profiles:=[];
  for z in ZList(8) do
    n:=Lg(Product(z)); e:=z[1]; r:=Length(z);
    if n<o then continue; fi;
    for k in [2..m-1] do
      for w in List(Partitions(k),a->List(a,b->2^b)) do
        d:=Length(w);
        if d<2 or (r=1 and w[1]<4) or (n=o and d>2) then continue; fi;
        hw:=Concatenation(List(w,x->List(z,y->Gcd(x,y))));
        h:=Lg(Product(hw));
        x:=ShallowCopy(w); x[1]:=Maximum(w[1],e);
        t:=Lg(HomCount(x,z));
        if t-h>=o or t>9 then continue; fi;
        for u in [Maximum(1,t-o)..Minimum(h,m-2)] do
          v:=m-u;
          if h>=n+u or (n=o and t=u+o) then continue; fi;
          for c in List(Partitions(u),a->List(a,b->2^b)) do
            if not Embeds(c,hw) then continue; fi;
            if (o=1 or h=u+o or (r=1 and t=u+o)) and c[1]<e then continue; fi;
            if r=1 then
              l:=Length(c)-1; sy:=l*(l+1)/2;
              if l>=2 and (sy>11-t or (t=u+o and sy+l>v)) then continue; fi;
            fi;
            if v=2 and k<>m-1 then continue; fi;
            if d=2 and Lg(Product(List(w,x->QuoInt(x,2))))+m-k<u then continue; fi;
            Add(profiles,[m,z,w,c,v,t,h]);
          od;
        od;
      od;
    od;
  od;
  return profiles;
end;;
for m in [9,10] do
  pr:=P8Profiles(m);
  for y in pr do Print("PROFILE ",y,"\n"); od;
  Print("COUNTS ",[m,Length(pr),Collected(List(pr,y->[y[2],Length(y[3]),y[5]]))],"\n");
od;
QUIT;
