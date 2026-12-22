Quick1:=true;;
Read("cosci/c2/gen1/metric.g");;
TestSm:=function(ids)
 local n,i,p,M,N,t,Ms,ms,g,r,G,V,W,b,c,z,K,sample,stats,j,a,start;
 stats:=[0,0,0,0,0,0]; sample:=[];start:=Runtime();
 for i in ids do
  if Runtime()-start>90000 then break;fi;
  p:=SmallGroup(128,i);stats[1]:=stats[1]+1;
  if Length(AbelianInvariants(p))<3 or not ForAny(AbelianInvariants(p),x->x mod 4=0) then continue; fi;
  Ms:=EvKernelsToC4(p); t:=EvTriples(p);
  for r in t[2] do
   N:=r[1]; if IsAbelian(N) then continue; fi;
   G:=t[1]{r[2]};
   if Length(Set(G,AbelianInvariants))>1 then continue;fi;
   if ForAny(G,g->DerivedSubgroup(g)=DerivedSubgroup(N)) then continue;fi;
   ms:=Filtered(Ms,M->IdGroup(M)=IdGroup(N) and ClosureGroup(M,N)=p);
   if Length(ms)=0 then continue;fi;
   stats[2]:=stats[2]+Length(ms); V:=List(G,CupTest);
   W:=List(G,CDtest);
   b:=Length(Set(V))=1; c:=Length(Set(W,x->x[1]))=1;
   if b then stats[3]:=stats[3]+Length(ms);fi;
   if c then stats[4]:=stats[4]+Length(ms);fi;
   if c and b then stats[5]:=stats[5]+Length(ms);fi;
   if c then
    for M in ms do
     if Length(Set(Concatenation(List(W,x->x[2]),[CDtest(M)[2],CDtest(N)[2]])))>1 then stats[6]:=stats[6]+1;fi;
    od;
   fi;
   if not i in sample then AddSet(sample,i);Print("id ",i," cupEq ",b," cdEq ",c," cd ",List(W,x->[x[1],Size(x[2])]),"\n");fi;
  od;
 od;
 Print("visited,eligible,cupEq,cdEq,bothEq,cdEq-noCommon ",stats,"\n");
end;;
TestSm(Concatenation([696,531],[1..530],[532..695],[697..2328]));
