SizeScreen([4000,24]);;
# Scalar dimension constraints for an escaping central involution.
Deficit:=function()
  local i,j,z,a,b,c,delta,lambda,beta,hit,rank,mi,rows,keep,table,
    choices,r0,r1,r2,u,v,x,T,q;
  i:=[1,0]*One(GF(2)); j:=[0,1]*One(GF(2)); rows:=0; keep:=0; table:=[];
  for z in [i,j,i+j] do
    for a in [0..1] do for b in [a..2] do for c in [a..2] do
      delta:=b-c;
      if delta<1 then continue;fi;
      for beta in [0,1] do for hit in [0,1] do
        if beta=1 and (z<>i or hit=0) then continue;fi;
        if beta=0 and b>a+1 then continue;fi;
        for lambda in [0,1] do
          rows:=rows+1;
          T:=[hit*One(GF(2))*z,beta*One(GF(2))*j+lambda*One(GF(2))*z];
          if c>0 then
            rank:=RankMat(Concatenation(T,[i]))-1;
          else rank:=RankMat(T);fi;
          if delta>=1+rank then
            keep:=keep+1;
            Assert(0,beta=0 and delta=1 and b=a+1 and c=a);
            Assert(0,hit=0 or (z=i and a=1));
            Add(table,[a,b,c,hit]);
          fi;
        od;
      od;od;
    od;od;od;
  od;
  Print("Scalar necessary conditions ",rows," tested, ",keep," retained; [a,b,c,hit] ",Collected(table),"\n");
end;;
Deficit();
QUIT;
