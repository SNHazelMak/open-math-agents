Read("evolve/evaluate.g");
Read("lean/L4/yes_leaf_O5d_1/cand_1.g");
dat:=O6Mark11();
p:=dat[1];m:=dat[2];n:=dat[3];gs:=List(dat[4],x->ClosureGroup(n,x));
Print("M ",EvInv(m){[11,12,13,14]},"\nN ",EvInv(n){[11,12,13,14]},"\n");
Print("G ",List(gs,x->EvInv(x){[11,12,13,14]}),"\n");
QUIT;
