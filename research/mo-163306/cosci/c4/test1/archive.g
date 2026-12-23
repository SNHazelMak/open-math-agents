Read("cosci/c4/test1/lib.g");;
ArchiveCheck4:=function(n,ids,cap)
 local i,t,sz,P,st,p,row,N,z,tt,G,y,l,trials,c,checks;
 t:=Runtime();st:=Stats4();sz:=0;checks:=[0,0,0,0];
 for i in ids do
  if Runtime()-t>cap then break;fi;
  sz:=sz+1;P:=SmallGroup(n,i);if IsAbelian(P) then continue;fi;
  if Length(AbelianInvariants(P))>5 then continue;fi;
  st.groups:=st.groups+1;p:=Polar4(P);tt:=EvTriples(P);
  for row in tt[2] do
   N:=row[1];G:=tt[1]{row[2]};
   Plane4(p,N,G,st);
  od;
  c:=CD4(p,P);
  for y in Concatenation(tt[1],List(tt[2],v->v[1])) do
   if In4(Mask4(p,y),c.H) then continue;fi;
   z:=Sub4(p,c.K);l:=Sub4(p,c.H);
   Assert(0,Index(z,Centralizer(z,y))>Index(y,Intersection(y,l)));
   checks[1]:=checks[1]+1;
  od;
 od;
 Print("archive order ",n," seen ",sz,"/",Length(ids)," stats ",st," strict checks ",checks[1]," ms ",Runtime()-t,"\n");
end;;
ArchiveCheck4(64,[1..267],115000);
ArchiveCheck4(128,Reversed(Archive2(128)),35000);
ArchiveCheck4(256,Reversed(Archive2(256)),40000);
ids512c4:=[];;
for l4 in SplitString(StringFile("search/out/triple_9_w0.txt"),"\n") do
 if StartsWith(l4,"TRIPLE 9 ") then Add(ids512c4,Int(SplitString(l4," ")[3]));fi;
 if Length(ids512c4)>=50 then break;fi;
od;
ArchiveCheck4(512,Set(ids512c4),65000);
