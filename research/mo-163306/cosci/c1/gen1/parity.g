OnlyFunctions:=true;;
Read("cosci/c1/gen1/probe.g");
OddTypes:=function(L)
 local arr;
 arr:=Collected(List(L,h->IdGroup(h)));
 return List(Filtered(arr,x->IsOddInt(x[2])),x->x[1]);
end;;
ParityProbe:=function(P,N,depth)
 local G,lev,Hs,A,j,B;
 G:=Filtered(MaximalSubgroups(P),g->IsSubgroup(g,N));
 lev:=[G[1],G[2],G[3]];
 for j in [1..depth] do
   lev:=Set(Filtered(Concatenation(List(lev,MaximalSubgroups)),h->IsNormal(P,h) and not IsSubgroup(N,h)));
   if lev=[] then break; fi;
   Hs:=List(G,g->Filtered(lev,h->IsSubgroup(g,h)));
   A:=List(Hs,l->Collected(List(l,x->AbelianInvariants(x))));
   B:=List(A,l->Filtered(l,t->IsOddInt(t[2])));
   Print(j," normal ",List(Hs,Length)," odd ab ",Length(Set(B,l->List(l,t->t[1]))));
   if Size(lev[1])<=256 then Print(" odd types ",Length(Set(Hs,OddTypes))); fi;
   Print("\n");
 od;
end;;
P0:=SmallGroup(128,696);;
M0:=EvKernelsToC4(P0);; t0:=EvTriples(P0);;
N0:=First(t0[2],t->ForAny(M0,m->Size(ClosureGroup(m,t[1]))=128 and EvIso(m,t[1])))[1];;
Print("SG(128,696)\n"); ParityProbe(P0,N0,5);
Read("evolve/cands/g9_A1.g");
P0:=Candidate();; Print("g9_A1\n"); ParityProbe(P0,Subgroup(P0,Pcgs(P0){[3..10]}),5);
if IsBound(extraGen1) then
  for nnn in extraGen1 do
    Print(nnn,"\n"); Read(Concatenation("evolve/cands/",nnn,".g"));
    P0:=Candidate(); M0:=EvKernelsToC4(P0); t0:=EvTriples(P0);
    N0:=First(t0[2],t->Length(Set(t0[1]{t[2]},AbelianInvariants))=1 and ForAny(M0,m->Size(ClosureGroup(m,t[1]))=Size(P0) and EvInv(m)=EvInv(t[1]) and EvIso(m,t[1])));
    if N0<>fail then ParityProbe(P0,N0[1],2); fi;
  od;
fi;
Print("PARITYDONE\n"); QUIT;
