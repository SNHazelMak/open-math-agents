Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c4/reflect/cd.g");;
ScreenH10:=function(P,n,i)
  local tr,r,N,G,Ms,M,D,cN,cG,cM,Q,hq,ok;
  if IsAbelian(P) then return; fi;
  Ms:=EvKernelsToC4(P); if Length(Ms)=0 then return; fi;
  tr:=EvTriples(P);
  for r in tr[2] do
    N:=r[1]; if IsAbelian(N) then continue; fi; G:=tr[1]{r[2]};
    for M in Ms do
      if Size(ClosureGroup(M,N))<>Size(P) then continue; fi;
      if IdGroup(M)<>IdGroup(N) then continue; fi;
      Inc("MN"); D:=Intersection(M,N);
      if Centralizer(P,N)<>Centre(N) then continue; fi;
      if not (IsSubset(D,B1(M)) and IsSubset(D,B1(N))) then continue; fi;
      Inc("H10_guard");
      cN:=CD(N); cG:=List(G,CD);
      if ForAll(cG,c->c[3]=cN[3] and c[1]=cN[1]) then
        Inc("H10_b1"); cM:=CD(M);
        if cM[4]<>cN[4] then Viol("H10",n,i,[Size(cM[4]),Size(cN[4]),cN[1],cM[1],IsSubset(D,cM[4]),IsSubset(D,cN[4])]);
        else Inc("H10_KMeqKN");
          if Size(cN[4])>1 then hq:=NaturalHomomorphismByNormalSubgroup(P,cN[4]);
            ok:=IdGroup(Image(hq,P)/Image(hq,M))=[4,1] and IdGroup(Image(hq,M))=IdGroup(Image(hq,N));
            if not ok then Viol("H10desc",n,i,[Size(cN[4])]); else Inc("H10_desc_ok"); fi; fi;
        fi;
      else Inc("H10_bnot1"); Print("bnot1 ",n," ",i," ",List(cG,c->[c[1],Size(c[3])]),[cN[1],Size(cN[3])],"\n"); fi;
    od;
  od;
end;;
st:=Runtime();;
for i in [1..NumberSmallGroups(128)] do if Runtime()-st>800000 then Print("CAP ",i,"\n"); break; fi; ScreenH10(SmallGroup(128,i),128,i); od;
Print("DONE H10 128 ",St,"\n");
QUIT;
