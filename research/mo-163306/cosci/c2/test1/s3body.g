Read("evolve/evaluate.g");;
st:=Runtime();;cnt:=0;;res:=[];;
for row in RowsF do
 if Runtime()-st>720000 then Print("CAP\n");break;fi;
 m:=Build8(row[1],row[2],row[3]);; P:=m[1];;M:=m[2];;N:=m[3];;
 t:=EvTriples(P);; G:=t[1]{First(t[2],x->x[1]=N)[2]};;
 cnt:=cnt+1;
 eM:=EvInv(M);;eN:=EvInv(N);;
 Print("ROW ",row[2]," evfail ",Filtered([1..14],i->eM[i]<>eN[i])," RtSig= ",RtSig(M)=RtSig(N)," RtTree= ",RtTree(M)=RtTree(N),
  " faithful ",Faithful(N,G)," CPN=ZN ",Centralizer(P,N)=Centre(N)," G-RtSig types ",Length(Set(G,RtSig))," t ",Runtime()-st,"\n");
od;
Print("S3 visited ",cnt," F-family markings (|P|=4096)\n");
