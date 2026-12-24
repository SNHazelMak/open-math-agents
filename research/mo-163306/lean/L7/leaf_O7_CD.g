SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c4/test1/lib.g");;

# Section 4g: use the actual commuting-pair maximum; test both
# the top bound and the identical-character alternatives.
CDPoints7:=function(n,cap)
  local X,P,id,m,H,K,Z,rs,start,st,L,g,j,q,a,b,c,h,S;
  st:=[0,0,0,0,0];start:=Runtime();
  for id in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    X:=SmallGroup(n,id);
    if IsAbelian(X) then continue;fi;
    P:=Polar4(X);m:=CD4(P,X);
    H:=Sub4(P,m.H);K:=Sub4(P,m.K);
    if H=X then continue;fi;
    Z:=Soc2(X);st[1]:=st[1]+1;
    rs:=AsList(RightTransversal(X,Z));
    for g in rs do
      if not g in H then
        st[2]:=st[2]+1;Assert(0,Index(K,Centralizer(K,g))>=4);
      fi;
    od;
    L:=Filtered(rs,g->g^2=One(X) and Index(X,Centralizer(X,g))=2);
    st[3]:=st[3]+Length(L);
    Assert(0,ForAll(L,g->g in H));
    for q in Combinations(L,2) do
      a:=q[1];b:=q[2];S:=Centralizer(X,a);
      if S<>Centralizer(X,b) then continue;fi;
      st[4]:=st[4]+1;c:=a*b;
      Assert(0,c^2=One(X) and Centralizer(X,c)=S);
      h:=First(GeneratorsOfGroup(X),g->not g in S);
      Assert(0,Length(Set([a,b,c],g->Comm(g,h)))=3);
      st[5]:=st[5]+1;
    od;
  od;
  Print("CD ",n," [proper tops, outside, points, identical characters, three values] ",st,"\n");
end;;
for nn7 in [16,32,64,128] do CDPoints7(nn7,8000);od;
QUIT;
