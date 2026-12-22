OnlyLayer:=true;;
Read("cosci/c1/test1/layers.g");;
H4Inspect:=function(id)
 local Q,dt,L,e,S,M,N,tup,lab,rows,Hs,gs,a,b,c,ms,ns,lab0;
 dt:=Filtered(parents4,x->x[2]=id);
 Q:=SmallGroup(128,id); L:=EvTriples(Q); e:=H4Univ(Q);
 S:=EvKernelsToC4(Q); rows:=[];
 for tup in dt do
  M:=S[tup[3]];N:=First(L[2],j->j[2]=tup[4])[1];
  gs:=Concatenation([M,N],L[1]{tup[4]});
  lab:=List(gs,U->List(H4Layer(e,U),p->[p[1],Set(p[2],v->Sum([1..Length(v)],k->2^(k-1)*IntFFE(v[k])))]));
  lab0:=[List(gs,U->IdGroup(U)[2]),lab];
  if not lab0 in rows then Print(id," ",lab0,"\n");Add(rows,lab0);fi;
 od;
end;;
for id4 in [696,698,699,1080] do H4Inspect(id4);od;
QUIT;
