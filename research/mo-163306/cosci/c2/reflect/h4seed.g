Read("cosci/c2/gen1/hybrid.g");;
ok:=Filtered(res1,x->x<>fail and x[1]>1);;
Print("H4 seed balanced nontrivial ",Length(ok)," entries ",ok,"\n");
d8:=Filtered(ok,x->x[1]=8 and x[2]=false);;
Print("degree 8 with w acting nontrivially (w not in core): ",Length(d8)," ",d8,"\n");
QUIT;
