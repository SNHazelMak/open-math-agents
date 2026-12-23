SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
O6Big := function(G)
  local sub,elem,ma,cm,m,cd,F,bot,top,J;
  sub:=List(ConjugacyClassesSubgroups(G),Representative);
  elem:=Filtered(sub,IsElementaryAbelian);
  ma:=Maximum(List(elem,Size));
  elem:=Filtered(elem,q->Size(q)=ma);
  if not ForAll(elem,q->Size(Centralizer(G,q))=ma) then return [0,0,0]; fi;
  cm:=List(sub,q->Size(q)*Size(Centralizer(G,q)));
  m:=Maximum(cm);
  if m=ma^2 then return [1,0,0]; fi;
  cd:=Filtered(sub,q->Size(q)*Size(Centralizer(G,q))=m);
  top:=First(cd,q->Size(q)=Maximum(List(cd,Size)));
  bot:=Centralizer(G,top);
  if not IsElementaryAbelian(bot) then return [1,1,0]; fi;
  Print("self-centralizing maxima not optimal ",IdGroup(G)," ",[ma,m,Size(bot),Size(top)],"\n");
  return [1,1,1];
end;;
for n in [8,16,32,64] do
  c:=[0,0,0];
  for i in [1..NrSmallGroups(n)] do
    c:=c+O6Big(SmallGroup(n,i));
  od;
  Print(n," ",c,"\n");
od;
QUIT;
