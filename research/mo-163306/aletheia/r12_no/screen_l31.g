SizeScreen([4000,24]);;
# Coordinates (t,d,e,f), orders (4,4,2,2). Generate all involutions
# preserving D and acting trivially on Y/D, then all compatible V-actions.
r31:=function()
  local vals,red,D,E,I,inv,info,a,b,c,d,A,B,C,p,q,h,r,k,L,S,j,t,stats,ct,x,y;
  red:=m->List(m,v->[v[1] mod 4,v[2] mod 4,v[3] mod 2,v[4] mod 2]);
  vals:=Cartesian([0..3],[0..3],[0,1],[0,1]);
  D:=Filtered(vals,v->v[1]=0); E:=Filtered(D,v->v[2] mod 2=0);
  I:=IdentityMat(4); inv:=[]; info:=function(m)
    local reduced;
    reduced:=Z(2)*(m-I);
    return [RankMat(reduced),Length(Set(red(vals*(m-I)))),reduced];
  end;
  for a in D do for b in E do for c in E do for d in E do
    A:=I+[a,b,c,d];
    if red(A*A)<>I then continue; fi;
    p:=info(A); if p[1]>0 then Add(inv,[red(A),p]); fi;
  od; od; od; od;
  ct:=0; stats:=[];
  for j in [1..Length(inv)] do
    A:=inv[j][1]; p:=inv[j][2];
    for k in [1..j-1] do
      B:=inv[k][1]; q:=inv[k][2];
      if p{[1,2]}<>q{[1,2]} then continue; fi;
      C:=red(A*B); if C<>red(B*A) then continue; fi;
      h:=info(C); if h{[1,2]}<>p{[1,2]} then continue; fi;
      L:=Concatenation(p[3],q[3]); S:=L{[2,3,4,6,7,8]};
      if RankMat(L)<2 or RankMat(S)=0 then continue; fi;
      ct:=ct+1; r:=p[1];
      if RankMat(L)<>2 or RankMat(S)<>2 or not IsZero(L*[0,1,0,0]*Z(2))
         or p[2]>4 or (r=2 and p[2]<>4) then Error("L31",A,B,p,q,h); fi;
      Add(stats,[r,p[2],Length(Set(red(Concatenation(vals*(A-I),vals*(B-I)))))]);
    od;
  od;
  Print("L31 nontrivial involutions, pairs, [rank, image size, union size] ",Length(inv)," ",ct," ",Collected(stats),"\n");
end;;
r31();;
Print("L31 DONE\n");
QUIT;
