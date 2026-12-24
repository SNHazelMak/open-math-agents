SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# The octet obstruction, using genuine order-four operators on abelian B.
EM7octet:=function()
 local n,i,B,g,s,U,I,c,b,t;
 c:=[0,0];
 for n in [8,16,32] do
  for i in [1..NrSmallGroups(n)] do
   B:=SmallGroup(n,i);
   if not IsAbelian(B) then continue;fi;
   for t in SylowSubgroup(AutomorphismGroup(B),2) do
    if Order(t)<>4 then continue;fi;
    U:=Subgroup(B,List(AsList(B),b->b^-1*Image(t,b)));
    if Exponent(U)<>2 or Index(U,Subgroup(B,Filtered(AsList(U),b->Image(t,b)=b)))<>2 then continue;fi;
    Assert(0,Size(Set(AsList(B),b->b^-1*Image(t^2,b)))=2);c[1]:=c[1]+1;
    for g in Filtered(AllSubgroups(B),g->Size(g)=4 and IsElementaryAbelian(g)) do
     Assert(0,Number(AsList(g),b->Image(t^2,b)=b)>=2);c[2]:=c[2]+1;
    od;
   od;
  od;
 od;
 Print("octet norm controls, binary planes: ",c,"\n");
end;;
EM7octet();

# Test the nonelementary norm correction from 8.2 on actual abelian
# groups: four successive generators u,e,i,j above an elementary I.
EM7norm:=function()
 local B,I,u,e,i,j,z,d,t,S,a,b,v,x,y,w,c,g,el,idx;
 c:=[0,0,0];
 for a in [0..3] do for b in [0..3] do for v in [0..1] do
  # In additive coordinates set 2e=v*z, 2i=a, 2j=b+v*u.
  # Construct as a quotient of an abelian group, then use its pc image.
  B:=AbelianGroup([2,2,2,4,4,4]);g:=GeneratorsOfGroup(B);
  el:=function(k) return g[1]^(k mod 2)*g[2]^QuoInt(k,2);end;
  x:=NaturalHomomorphismByNormalSubgroup(B,Subgroup(B,
     [g[4]^2*g[1]^v,g[5]^2*el(a),g[6]^2*el(b)*g[3]^v]));
  B:=Image(x);g:=List(g,y->Image(x,y));
  z:=g[1];d:=g[2];u:=g[3];e:=g[4];i:=g[5];j:=g[6];I:=Subgroup(B,[z,d]);
  t:=GroupHomomorphismByImages(B,B,g,[z,d,u*z,e*d*z^v,i*u,j*e]);
  Assert(0,t<>fail and IsBijective(t) and Order(t)=4);
  S:=t^2;
  Assert(0,Image(S,i)=i*z and Image(S,j)=j*d);
  Assert(0,ForAll(AsList(B),y->y^2 in Subgroup(B,[u,z,d])));
  Assert(0,Filtered(AsList(B),y->Image(t,y)=y)=AsList(I)
           or Set(AsList(I))=Set(Filtered(AsList(B),y->Image(t,y)=y)));
  c[1]:=c[1]+1;
  if Exponent(B)>2 then c[2]:=c[2]+1;fi;
  if not j^2 in I then c[3]:=c[3]+1;fi;
 od;od;od;
 Print("plane norm controls, nonelementary, square outside I: ",c,"\n");
end;;
EM7norm();

EM7quad:=function()
 local one,v,z,e,d,i,j,s,l,t,g,vec,h,a,b,p,q,m,ct,r,k,K,Q,rows,F,n,
  x,u,W,theta,H,em,imgs,sets,obs,planes,alls,ans,w0,p0,c0;
 F:=GF(2);one:=IdentityMat(7,F);z:=one[1];d:=one[2];u:=one[4];e:=one[5];i:=one[6];j:=one[7];
 vec:=AsList(VectorSpace(F,one{[1..3]}));
 s:=NullMat(7,7,F);s[6]:=z;s[7]:=d;
 t:=NullMat(7,7,F);t[4]:=z;t[5]:=d;t[6]:=u;t[7]:=e;
 Assert(0,t^2=s);
 ct:=[0,0,0,0,0];
 for a in vec do for b in vec do
  l:=NullMat(7,7,F);l[6]:=a;l[7]:=b;
  if RankMat(l)<>2 or RankMat(s+l)<>2 then continue;fi;
  for x in [0,1] do for p in vec do for q in vec do
   # Choose G on i,j. G(e) is forced by evaluating the relation at j.
   g:=NullMat(7,7,F);g[6]:=p;g[7]:=u+q;g[5]:=z+x*b;
   if g*t+t*g<>x*l then continue;fi;
   Assert(0,x=0 and e*g=z and RankMat(g)>=2 and RankMat(g+l)>=2);
   Assert(0,Size(Group([one+t,one+l,one+g]))=16);
   ct[1]:=ct[1]+1;
   for h in [i,j,i+j] do
    if h*l<>e*g then continue;fi;
    Assert(0,h<>i and RankMat([z,h*g,i*l])=3);ct[2]:=ct[2]+1;
   od;
  od;od;od;
 od;od;
 # Normalize q_r=1 and R to the inclusion of a plane in dimension 3.
 one:=IdentityMat(3,F);r:=one{[1,2]};W:=AsList(VectorSpace(F,one));
 for K in Tuples(W,2) do
  if RankMat(K)<>1 or RankMat(r+K)<>2 then continue;fi;
  for Q in Tuples(AsList(VectorSpace(F,IdentityMat(2,F))),2) do
   if RankMat(Q*K)<>0 or RankMat(IdentityMat(2,F)+Q)<>2 then continue;fi;
   m:=K+Q*r;
   Assert(0,RankMat(m)<=1);ct[3]:=ct[3]+1;
   if RankMat(m)=0 then
    Assert(0,RankMat(Q)=1 and RankMat(Q^2)=0);ct[4]:=ct[4]+1;
   fi;
  od;
 od;
 # The three lines. Coordinates of C/I: p (kernel of K), p', w, c.
 # R on the first plane normalized to the inclusion, K sends p' to p.
 # Check all rank-two Y columns with a rank-two sum in this output space.
 n:=0*one[1];w0:=one[1];p0:=one[2];
 for theta in Tuples(W,2) do
  if RankMat(theta)<>2 or RankMat(theta+r)<>2 then continue;fi;
  for q in W do
   if RankMat([w0,p0,q])<>3 then continue;fi;
   for a in W do
    K:=[n,w0,n,q];m:=[w0,p0,n,a];
    obs:=[];
    for h in [[1,0],[0,1],[1,1]] do
     H:=[n,n,h*r,h*theta];imgs:=[];
     for v in AsList(VectorSpace(F,IdentityMat(4,F))) do
      rows:=[v*K,v*m,v*H];
      if RankMat(rows)=1 then Add(imgs,First(rows,x->x<>n));fi;
     od;
     Add(obs,[Length(imgs),Length(Set(imgs))]);
    od;
    Assert(0,Length(Set(obs))>1);ct[5]:=ct[5]+1;
   od;
  od;
 od;
 Print("commutation controls, forced columns, q tests, q equalities, profile triples: ",ct,"\n");
end;;
EM7quad();
QUIT;
