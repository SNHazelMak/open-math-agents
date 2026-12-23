# Independent line-incidence check. Work directly in the joint span;
# the output space of one line is the span of its own six entries.
SizeScreen([4000,24]);;
EEB:=List([0..255],n->List([0..7],k->QuoInt(n,2^k) mod 2)*One(GF(2)));;
EEX:=List(EEB,v->List(EEB,w->Sum([1..8],i->Int((v+w)[i])*2^(i-1))));;
EEPlus:={i,j}->EEX[i+1][j+1];;
EENext:=xs->[0..2^(1+LogInt(Maximum(xs),2))];;
EECache:=NewDictionary([1,1,1,1,1],true);;
EEProfile:=function(d,t,z,h)
 local a,arr,all,index,r,s,u,i,j,p,m,q,y,val,code,profile,alpha,key;
 key:=[d,t,z,h,0];val:=LookupDictionary(EECache,key);
 if val<>fail then return val;fi;
 arr:=[[1,2,0,t],[0,1,0,d],[0,0,z,h]];
 for i in [[1,2],[1,3],[2,3],[1,6]] do
  Add(arr,List([1..4],j->EEPlus(arr[i[1]][j],arr[i[2]][j])));
 od;
 all:=[0];for a in [1,2,d,t,z,h] do
  if not a in all then Append(all,List(all,w->EEPlus(w,a)));fi;
 od;
 # Work with bitsets of the actual nonzero values occurring in each slot.
 r:=[];s:=List([1..15],j->[]);
 for i in [1..7] do
  u:=[0];
  for a in arr[i] do Append(u,List(u,w->EEPlus(w,a)));od;
  if Size(Set(u))<4 then AddDictionary(EECache,key,false);return false;fi;
  Add(r,Set(u));for j in [1..15] do AddSet(s[j],u[j+1]);od;
 od;
 p:=y->[Number(r,b->y in b),Number(s,b->y in b)];
 profile:=SortedList(List(Difference(all,[0]),p));
 alpha:=p(1);
 val:=[profile,alpha=Last(profile) and alpha[1]=6 and Number(profile,b->b=alpha)=1];
 AddDictionary(EECache,key,val);return val;
end;;
EETripleRun:=function()
 local d,t,z,h,v,w,x,y,a,b,c,n;
 n:=0;
 for d in [2,3,4] do for t in EENext([2,d]) do
 for z in EENext([2,d,t]) do for h in EENext([2,d,t,z]) do
  if z=0 or h=0 or z=h then continue;fi;
  a:=EEProfile(d,t,z,h);if a=false then continue;fi;
  for v in EENext([2,d,t,z,h]) do for w in EENext([2,d,t,z,h,v]) do
   x:=EEPlus(z,v);y:=EEPlus(h,w);
   if v=0 or w=0 or v=w or x=0 or y=0 or x=y then continue;fi;
   b:=EEProfile(d,t,v,w);if b=false or a[1]<>b[1] then continue;fi;
   c:=EEProfile(d,t,x,y);if c=false or a[1]<>c[1] then continue;fi;
   n:=n+1;Assert(0,a[2] and b[2] and c[2]);
  od;od;
 od;od;od;od;
 Print("equal-profile triples: ",n,"\n");
end;;
EETripleRun();

# EE2 with image of N of dimension two. Keep the joint coordinates.
EEPlaneProfile:=function(p,q,b,d,z,h)
 local arr,all,a,i,j,u,r,s,profile;
 arr:=[[1,b,0,d],[0,p,0,q],[0,0,z,h]];
 for i in [[1,2],[1,3],[2,3],[1,6]] do
  Add(arr,List([1..4],j->EEPlus(arr[i[1]][j],arr[i[2]][j])));
 od;
 all:=[0,1,2,3];
 for a in [z,h] do
  if not a in all then Append(all,List(all,w->EEPlus(w,a)));fi;
 od;
 r:=[];s:=List([1..15],j->[]);
 for i in [1..7] do
  u:=[0];
  for a in arr[i] do Append(u,List(u,w->EEPlus(w,a)));od;
  if Size(Set(u))<4 then return false;fi;
  Add(r,Set(u));for j in [1..15] do AddSet(s[j],u[j+1]);od;
 od;
 profile:=List(Difference(all,[0]),y->[Number(r,v->y in v),Number(s,v->y in v)]);
 return [SortedList(profile),Length(all),Length(all)=16 and
    Minimum(profile{[1..3]})>Maximum(profile{[4..15]})];
end;;
EEPlaneRun:=function()
 local pq,p,q,b,d,z,h,v,w,x,y,a,aa,aaa,n,m;
 n:=0;m:=0;
 for pq in [[1,2],[2,1]] do p:=pq[1];q:=pq[2];
 for b in [0,2] do for d in [0,2] do
  for z in EENext([2]) do for h in EENext([2,z]) do
   a:=EEPlaneProfile(p,q,b,d,z,h);if a=false then continue;fi;
   for v in EENext([2,z,h]) do for w in EENext([2,z,h,v]) do
    if Maximum([z,h,v,w])<4 then continue;fi;
    x:=EEPlus(z,v);y:=EEPlus(h,w);
    aa:=EEPlaneProfile(p,q,b,d,v,w);if aa=false or a[1]<>aa[1] then continue;fi;
    aaa:=EEPlaneProfile(p,q,b,d,x,y);if aaa=false or a[1]<>aaa[1] then continue;fi;
    n:=n+1;
    Assert(0,ForAll([a,aa,aaa],s->s[2]=16 and s[3]));
    if Maximum([z,h,v,w])<16 then m:=m+1;fi;
   od;od;
  od;od;
 od;od;od;
 Print("EE2 [equal profiles, combined span dimension four]: ",[n,m],"\n");
end;;
EEPlaneRun();
QUIT;
