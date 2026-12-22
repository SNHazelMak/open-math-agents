Read("cosci/c2/test1/rootlib.g");;
# How much separating power does RtSig add to the evaluator's 14 invariants (EvInv), and vice versa?
for n in [64,128] do
 st:=Runtime();
 L:=List([1..NrSmallGroups(n)],i->[EvInv(SmallGroup(n,i)),RtSig(SmallGroup(n,i)),i]);
 ev:=Set(List(L,x->x[1]));; rs:=Set(List(L,x->x[2]));; both:=Set(List(L,x->x{[1,2]}));;
 Print("order ",n,": groups ",Length(L)," EvInv classes ",Length(ev)," RtSig classes ",Length(rs),
   " joint classes ",Length(both)," time ",Runtime()-st,"\n");
 # examples: EvInv-equal but RtSig-different
 ex:=[];
 for e in ev do
  s:=Filtered(L,x->x[1]=e);
  if Length(Set(s,x->x[2]))>1 and Length(ex)<5 then Add(ex,List(s,x->x[3]));fi;
 od;
 Print("  EvInv-equal but RtSig-split examples: ",ex,"\n");
od;
Print("visited 2595 groups\n");
