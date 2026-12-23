Read("cosci/c4/test1/lib.g");;
H1Data:=fail;;
Archive4:=function(path)
 local d,P,a,M,N,G,p,st,ok,tt,tr,Ms,iso,r,k;
 Print("start ",path,"\n");
 Read(path);
 if StartsWith(path,"cosci/c1/test1") then
  P:=Candidate();a:=Pcgs(P);k:=Length(a);M:=Subgroup(P,a{Difference([1..k],[3,9])});N:=Subgroup(P,a{[3..k]});
  iso:=GroupHomomorphismByImages(M,N,a{Difference([1..k],[3,9])},a{Concatenation([3,4,6,5,9,8,7,11,10],[12..k])});
  Assert(0,iso<>fail and IsBijective(iso));
 elif EndsWith(path,"weak.g") then d:=H1Data();P:=d.P;M:=d.M;N:=d.N;
 else
  P:=Candidate();Ms:=EvKernelsToC4(P);tt:=EvTriples(P);M:=fail;
  for tr in tt[2] do
   N:=tr[1];if Size(DerivedSubgroup(N))<>16 then continue;fi;
   M:=First(Ms,m->Size(ClosureGroup(m,N))=Size(P) and AbelianInvariants(m)=AbelianInvariants(N) and EvIso(m,N));
   if M<>fail then break;fi;
  od;
  Assert(0,M<>fail);
 fi;
 Assert(0,IsNormal(P,M) and IsNormal(P,N) and AbelianInvariants(P/M)=[4] and AbelianInvariants(P/N)=[2,2] and ClosureGroup(M,N)=P);
 G:=Filtered(MaximalSubgroups(P),g->IsSubset(g,N));Assert(0,Length(G)=3);
 p:=Polar4(P);st:=Stats4();
 ok:=Plane4(p,N,G,st);
 if StartsWith(path,"cosci/c1/test1") or PositionSublist(path,"axis")<>fail then Mark4(p,M,N,ok,st);fi;
 r:=List(Concatenation([P,Intersection(M,N),M,N],G),X->CD4(p,X));
 Print("near ",path," ",Size(P)," polar ",Length(p.lat)," [P D M N G...] m,H,K,count ",
 List(r,c->[c.m,SizeBlist(c.H),SizeBlist(c.K),Length(c.mem)])," local,one,both,full=", [st.localOk,st.one,st.both,st.full],"\n");
end;;
for f4 in ["cosci/c1/test1/cand_cross.g","cosci/c1/test1/cand_stem.g","cosci/c1/test3/cand_axis1.g",
 "cosci/c1/test3/cand_axis2.g","cosci/c1/test3/cand_h1weak.g"] do Archive4(f4);od;
