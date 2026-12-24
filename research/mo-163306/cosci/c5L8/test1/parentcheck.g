SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
FRun:=function(n,ids,f) local a; a:=List(ids,i->[Length(AbelianInvariants(SmallGroup(n,i))),i<26979]);Print(Length(ids)," ",Collected(a),"\n");end;;FF256(1,56092,P->true);
QUIT;
