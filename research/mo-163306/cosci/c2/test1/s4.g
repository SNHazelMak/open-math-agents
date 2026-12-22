Read("cosci/c2/test1/rootlib.g");;
S4One:=function(file)
 local P,t,Ms,r,N,G,M,eN,k,st;
 st:=Runtime();
 Read(file);
 P:=ValueGlobal("Candidate")();
 if not IsPcGroup(P) then P:=Image(IsomorphismPcGroup(P));fi;
 t:=EvTriples(P);Ms:=EvKernelsToC4(P);
 for r in t[2] do
  N:=r[1];G:=t[1]{r[2]};eN:=EvInv(N);
  for M in Filtered(Ms,M->CaseTwo(P,M,N) and EvInv(M)=eN) do
   k:=List(G,EvInv);
   Print(file," |P|=",Size(P)," N#",Position(t[2],r)," EvInv-equal M; G EvInv types ",Length(Set(k)),
     " G RtSig types ",Length(Set(G,RtSig))," RtSig(M)=RtSig(N) ",RtSig(M)=RtSig(N),
     " inv ",List(G,X->Number(X,x->x^2=One(X)))," faithful ",Faithful(N,G),"\n");
  od;
 od;
 Print(file," done, time ",Runtime()-st,"\n");
end;;
for f in ["evolve/cands/g9_A1.g","evolve/cands/g10_B2.g"] do S4One(f); od;
Print("S4 visited 2 candidates\n");
