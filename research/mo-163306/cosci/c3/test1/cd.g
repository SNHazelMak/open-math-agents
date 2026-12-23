SkipH5Local:=true;;
Read("cosci/c3/test1/local.g");;

H5Modules:=function(n,ids,limit)
 local X,i,sg,mx,A,c,H,K,a,e,alist,checks,t,st,q,sec,D,W,k,B,P,d,kind,Y,J,T,cd,s,ph;
 t:=Runtime();st:=List([1..8],j->0);checks:=[];
 for i in ids do
  if Runtime()-t>limit then break;fi;
  X:=SmallGroup(n,i);
  if IsAbelian(X) or Length(AbelianInvariants(X))>4 then continue;fi;
  sg:=AllSubgroups(X); c:=H5CD(X,sg);H:=c[3];K:=c[4];
  Assert(0,H<>fail and K<>fail and Centre(H)=K);
  st[1]:=st[1]+1;
  if IsElementaryAbelian(K) then
   st[2]:=st[2]+1;
   if H<>X then st[3]:=st[3]+1;fi;
   for e in [1,2] do
    alist:=Filtered(sg,A->IsAbelian(A) and Exponent(A)<=2^e);
    Assert(0,ForAll(H5Max(alist),A->IsSubset(H,A) and IsSubset(A,K)));
    for A in alist do
     if not IsSubset(H,A) then
      st[4]:=st[4]+1;
      Assert(0,Index(A,Intersection(A,H))<Index(K,Centralizer(K,A)));
     fi;
    od;
   od;
  fi;
  for D in sg do
   if not Index(X,D) in [2,4] or not IsSubset(D,DerivedSubgroup(X)) then continue;fi;
   W:=Soc2(D);
   if Index(X,D)=2 then
    if Index(W,Centralizer(W,X))<>2 then continue;fi;
    kind:="line";
   elif IsSubset(D,FrattiniSubgroup(X)) then
    Y:=Filtered(MaximalSubgroups(X),A->IsSubset(A,D));
    if not ForAll(Y,A->Index(W,Centralizer(W,A))>=2) or Index(W,Centralizer(W,X))<4 then continue;fi;
    kind:="plane";
    if ForAll(Y,A->Index(W,Centralizer(W,A))=2) and Index(W,Centralizer(W,X))=4 then
     st[8]:=st[8]+1;
    fi;
   else
    Y:=First(MaximalSubgroups(X),A->IsSubset(A,D));
    if Index(W,Centralizer(W,Y))<2 or Index(W,Centralizer(W,X))<4 then continue;fi;
    kind:="cyclic";
   fi;
   cd:=H5CD(D,Filtered(sg,A->IsSubset(D,A)));
   Assert(0,cd[1]=c[1] and Intersection(H,D)=cd[3] and ClosureGroup(K,W)=cd[4]);
   Assert(0,Agemo(K,2,1)=Agemo(cd[4],2,1));
   if kind="line" then st[5]:=st[5]+1;
   elif kind="plane" then st[6]:=st[6]+1;
   else st[7]:=st[7]+1;fi;
   Add(checks,[kind,Index(H,cd[3])]);
  od;
 od;
 Print("CD order ",n," stats ",st," indices ",Collected(checks)," CPU ms ",Runtime()-t,"\n");
end;;
for n5 in [16,32,64] do H5Modules(n5,[1..NumberSmallGroups(n5)],50000);od;
for n5 in [128,256] do H5Modules(n5,Archive2(n5),40000);od;
H5Modules(512,List([0..999],j->1+9973*j),30000);
