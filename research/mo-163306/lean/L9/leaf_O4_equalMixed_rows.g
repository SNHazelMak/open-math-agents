SizeScreen([4000,24]);;
em9Rows:=function(outside)
 local d,r,s,w,u,v,l,one,k1,k2,h,a,b,Y,F,H,A,R,W,U,z,x,y,t,g,cnt,rank,phi,chi,ps,j;
 d:=6; if outside then d:=8;fi;
 # Basis z1,z2,(r),s,w,u,v,(l) for the right module.
 r:=1; s:=3; if outside then r:=3; s:=4; fi;
 w:=s+1; u:=s+2; v:=s+3; l:=s+4;
 one:=IdentityMat(d,GF(2));
 k1:=MutableCopyMat(one); k2:=MutableCopyMat(one); h:=MutableCopyMat(one);
 k1[w][1]:=Z(2); k2[w][2]:=Z(2);
 h[s][r]:=Z(2); h[u][w]:=Z(2);
 if outside then k1[v][s]:=Z(2); k2[l][s]:=Z(2);
 else k1[u][s]:=Z(2); k2[v][s]:=Z(2); fi;
 a:=Comm(h,k1); b:=Comm(h,k2); A:=Group(a,b); Y:=Group(k1,k2,a,b);
 F:=Group(h,a,b); H:=Group(h,k1,k2);
 Assert(0,IsElementaryAbelian(Y) and IsNormal(H,Y) and IsElementaryAbelian(F) and IsNormal(H,F));
 Assert(0,Index(Y,A)=4 and Index(H,F)=4 and Intersection(Y,F)=A);
 if outside then Assert(0,Size(A)=4);else Assert(0,Size(A)=2);fi;
 R:=one{[1..s-1]}; W:=Concatenation(R,[one[w]]); U:=one{[1..s]};
 rank:=x->RankMat(x-one);
 Assert(0,ForAll(AsList(H),x->x=one or rank(x)>=2));
 Assert(0,ForAll(AsList(Y),x->ForAll(AsList(Y),y->(x-one)*(y-one)=0*one)));
 Assert(0,ForAll(AsList(F),x->W*x=W));
 Assert(0,ForAll(AsList(H),x->R*x=R));
 Assert(0,ForAll(AsList(Y),x->U*x=U));
 cnt:=[0,0,0];
 for g in AsList(F) do
   if rank(g)<>2 or RankMat(Concatenation(W,g-one))<>Length(W)
       or RankMat(Concatenation(R,g-one))=Length(R) then continue;fi;
   cnt[1]:=cnt[1]+1;
   phi:=(TransposedMat(g-one))[w]; chi:=(TransposedMat(g-one))[r];
   ps:=Set(List(AsList(Y),x->(x-one)*chi));
   Assert(0,Length(ps)=4 and RankMat(ps)=2 and RankMat(Concatenation(ps,[chi]))=3);
   Assert(0,RankMat(Concatenation(ps,[chi,phi]))=s);
   Assert(0,ForAll(AsList(F),x->IsZero((x-one)*(g-one))));
   Assert(0,ForAll(AsList(H),x->ForAll(ps,y->IsZero((x-one)*y))));
   for x in AsList(Y) do
      if x in A then continue;fi;
      z:=one[w]*(x-one);
      j:=Comm(g,x);
      Assert(0,j in Centre(H) and ((j=one)=(z=one[r])));
      if RankMat(Concatenation(g-one,[z]))>2 then
        Assert(0,not Comm(g,x)=one and Comm(g,x) in A);cnt[2]:=cnt[2]+1;
      fi;
   od;
   for t in AsList(H) do
      if RankMat(Concatenation(R,t-one))=Length(R) then
        Assert(0,t in F);cnt[3]:=cnt[3]+1;
      fi;
   od;
 od;
 Print("outside=",outside," H,Y,Y0=",List([H,Y,A],Size)," tests=",cnt,"\n");
end;;
em9Rows(false);em9Rows(true);
QUIT;
