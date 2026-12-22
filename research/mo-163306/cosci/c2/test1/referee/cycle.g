SizeScreen([4000,24]);;
Read("cosci/c2/test1/rootlib.g");;
Read("aletheia/r8_yes/build.g");;
startCycle:=Runtime();;
buildText:=StringFile("aletheia/r8_yes/build.g");;
hook:="  return [P,M,N,base];";;
testTau:=function(sub,f,s,tH,P,N,M)
 local u,w,hom,T,L,i;
 u:=GeneratorsOfGroup(sub);w:=Image(s,tH);
 hom:=GroupHomomorphismByImages(P,P,List(u,x->Image(f,x)),List(u,x->Image(f,x^w)));
 if hom=fail or not IsBijective(hom) or Order(hom)<>3 or Image(hom,N)<>N then Error("not a cycle");fi;
 T:=EvTriples(P);L:=T[1]{First(T[2],r->r[1]=N)[2]};
 if Set(L,X->Image(hom,X))<>Set(L) or Image(hom,L[1])=L[1] or Length(Set(L,RtSig))<>1 then Error("bad G action");fi;
 if Size(P)=4096 and Collected(List(M,Order))<>Collected(List(N,Order)) then Error("order mismatch");fi;
 if RtSig(M)=RtSig(N) or IsAbelian(N) or not Faithful(N,L) or Centralizer(P,N)<>Centre(N) then Error("bad marking");fi;
end;;
Read(InputTextString(ReplacedString(buildText,hook,Concatenation("  testTau(sub,f,s,tH,P,N,M);\n",hook))));;
Read(InputTextString(ReplacedString(ReplacedString(StringFile("cosci/c2/test1/s3.g"),
  "Read(\"aletheia/r8_yes/build.g\");;",""),"Read(\"cosci/c2/test1/s3body.g\");","")));;
ct:=0;; fails:=[];;
for row in RowsF do
 if Runtime()-startCycle>160000 then break;fi;
 m:=Build8(row[1],row[2],row[3]);ct:=ct+1;
 e:=List(m{[2,3]},EvInv);Add(fails,Filtered([1..14],i->e[1][i]<>e[2][i]));
od;
Print("S3 R4 visited ",ct," groups, failures by EvInv index: ",Collected(fails),"\n");
m:=Build8(128,1621,[[65,52,21,24],[114,17,59,26],[2,47,97,23],6]);;
Print("R4 visited A1 too; total ",ct+1," markings, ms ",Runtime()-startCycle,"\n");
