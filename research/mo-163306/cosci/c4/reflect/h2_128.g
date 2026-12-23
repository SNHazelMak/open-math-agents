Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c4/reflect/cd.g");;
ids:=Filtered([1..2328],j->j mod 7=0);;
ScreenCDH2:=function(P,n,i)
  local tr,r,N,G,cN,cG,cP;
  if IsAbelian(P) then return; fi;
  tr:=EvTriples(P); cP:=fail;
  for r in tr[2] do
    N:=r[1]; G:=tr[1]{r[2]};
    cN:=CD(N); cG:=List(G,CD);
    if ForAll(cG,c->c[1]=cN[1] and c[3]=cN[3]) then
      Inc("H2_cond");
      if cP=fail then cP:=CD(P); fi;
      if cP[1]<>cN[1] then Viol("H2m",n,i,[cP[1],cN[1]]); fi;
      if not ForAll(cP[2],X->IsSubset(N,X) or Size(ClosureGroup(N,X))=Size(P)) then Viol("H2line",n,i,[cP[1],cN[1]]); fi;
    fi;
  od;
end;;
st:=Runtime();;
for i in [250..267] do ScreenCDH2(SmallGroup(64,i),64,i); od;
Print("done64 ",St,"\n");
for i in ids do if Runtime()-st>780000 then Print("CAP ",i,"\n"); break; fi; ScreenCDH2(SmallGroup(128,i),128,i); od;
Print("DONE H2 ",St,"\n");
QUIT;
