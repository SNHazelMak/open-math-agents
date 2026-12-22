Skip1:=true;;
Read("cosci/c2/test1/rootlib.g");;
Read("cosci/c2/gen1/check.g");;
st:=Runtime();;
for m1 in [A1,A2,B1] do
 Dump1(m1);
 G1:=OurG(m1);
 T1:=Concatenation([m1[2],m1[3]],G1);
 Print("RtSig equal M=N: ",RtSig(m1[2])=RtSig(m1[3]),"  #G types RtSig: ",Length(Set(G1,RtSig)),"\n");
 tr:=List(T1,RtTree);
 Print("RtTree equal M=N: ",tr[1]=tr[2],"  #G types RtTree: ",Length(Set(tr{[3..5]})),"\n");
 Print("faithful ",Faithful(m1[3],G1)," C_P(N)=Z(N) ",Centralizer(m1[1],m1[3])=Centre(m1[3]),"\n");
 Print("time ",Runtime()-st,"\n");
od;
Print("visited 3 markings\n");
