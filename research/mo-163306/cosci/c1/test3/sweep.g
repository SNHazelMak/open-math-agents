SizeScreen([4000,24]);;
OnlyFunctions:=true;;
Read("cosci/c1/gen1/probe.g");;
PairList:=function()
  local L,A,f,s,r,w;
  L:=[]; A:=[];
  for f in ["search/out/pair_8_w0.txt","search/out/pair_8_w1.txt"] do
    s:=InputTextFile(f);
    while true do
      r:=ReadLine(s); if r=fail then break; fi;
      w:=SplitString(r," \n");
      if w[1]="PAIR" then Add(L,Int(w[3]));
      elif w[1]="PDONE" then Append(A,[Int(w[3])..Int(w[4])]); fi;
    od;
    CloseStream(s);
  od;
  Assert(0,Set(A)=[1..NumberSmallGroups(256)]);
  return Set(L);
end;;
Profiles:=[];;
Cached:=function(G)
  local id,fs,j,x,roots,cut;
  id:=IdGroup(G); j:=id[1];
  if not IsBound(Profiles[j]) then Profiles[j]:=[]; fi;
  if not IsBound(Profiles[j][id[2]]) then
    fs:=FS(G);
    roots:=List([1..Length(fs[1][1][3])],k->Sum(fs,c->c[2]*c[1][1]*c[1][3][k]));
    cut:=function(i) return Collected(Concatenation(List(fs,c->List([1..c[2]],x->c[1]{i})))); end;
    Profiles[j][id[2]]:=[cut([1]),roots,cut([1,2]),cut([1,3]),fs];
  fi;
  return Profiles[j][id[2]];
end;;
NowH:=function() return QuoInt(NanosecondsSinceEpoch(),10^6); end;;
StartH:=NowH();;
RunH:=function(n,ids)
  local s,idx,P,ab,tt,Ms,t,N,G,MM,M,key,rows,H,iso,i,j,act;
  s:=List([1..2],x->[0,0,0,0,0,0,0,0]);
  Print("order ",n," parents ",Length(ids),"\n");
  for idx in [1..Length(ids)] do
    if NowH()-StartH>405000 then Print("partial through ",idx-1,"\n"); break; fi;
    P:=SmallGroup(n,ids[idx]); ab:=AbelianInvariants(P);
    if Length(ab)<3 or not ForAny(ab,a->a mod 4=0) or IsAbelian(P) then continue; fi;
    tt:=EvTriples(P);
    Ms:=fail;
    for t in tt[2] do
      G:=tt[1]{t[2]};
      if Length(Set(G,AbelianInvariants))<>1 then continue; fi;
      N:=t[1]; if IsAbelian(N) then continue; fi;
      if Ms=fail then Ms:=EvKernelsToC4(P); fi;
      MM:=Filtered(Ms,m->AbelianInvariants(m)=AbelianInvariants(N) and Size(ClosureGroup(m,N))=n);
      if MM=[] then continue; fi;
      MM:=Filtered(MM,m->Cached(m)[5]=Cached(N)[5]);
      if MM=[] then continue; fi;
      H:=List(G,Cached);
      act:=Size(DerivedSubgroup(G[1]))>Size(DerivedSubgroup(N));
      for M in MM do
        iso:=EvIso(M,N);
        if iso then j:=1; else j:=2; fi;
        s[j][1]:=s[j][1]+1;
        if act then s[j][2]:=s[j][2]+1; fi;
        for i in [1..5] do
          if Length(Set(H,h->h[i]))=1 then s[j][i+2]:=s[j][i+2]+1; fi;
        od;
        if Length(Set(H,h->h{[1,2]}))=1 then s[j][8]:=s[j][8]+1; fi;
        if Length(Set(H))=1 then Print("HIT ",[n,ids[idx],t[2],Position(Ms,M),iso,List(G,IdGroup)],"\n"); fi;
      od;
    od;
    if idx mod 500=0 then Print("partial ",idx," ",s," ms ",NowH()-StartH,"\n"); fi;
  od;
  Print("summary ",n," ",s," ms ",NowH()-StartH,"\n");
end;;
if not IsBound(NoSweep) then
  Print("rows iso / FS-equal but noniso. Columns: total faithful degree roots degree+cond degree+indicators all degree&roots\n");
  for ns in [16,32,64,128] do RunH(ns,[1..NumberSmallGroups(ns)]); od;
  RunH(256,PairList());
fi;
