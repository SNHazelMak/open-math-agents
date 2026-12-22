SizeScreen([4000,24]);;
Read("cosci/c2/test1/rootlib.g");;
RefSep:=function()
 local n,numbers,st,P,i,part1,part2,both,es,rs,a,b;
 n:=64;st:=Runtime();es:=[];rs:=[];a:=fail;b:=fail;
 for i in [1..NrSmallGroups(n)] do
  if Runtime()-st>30000 then break;fi;
  P:=SmallGroup(n,i);Add(es,EvInv(P));Add(rs,RtSig(P));
  if a=fail and rs[Position(es,es[i])]<>rs[i] then a:=[Position(es,es[i]),i];fi;
  if b=fail and es[Position(rs,rs[i])]<>es[i] then b:=[Position(rs,rs[i]),i];fi;
 od;
 Print("Order 64 visited ",Length(es)," groups; EvInv equal but RtSig differs ",a,"; RtSig equal but EvInv differs ",b,"\n");
end;;
RefSep();
