SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
LayerTotal:=rec();; Read("cosci/c5L8/test1/layer.g");;FCheck:=FLayer;; for n in [16,32,64,128] do LayerTotal:=LayerStats(); FRun(n,[1..NumberSmallGroups(n)],P->true);Print("layer ",n," ",LayerTotal,"\n");od; LayerTotal:=LayerStats();; FF256(1,56092,P->Length(AbelianInvariants(P))=3);Print("layer 256 ",LayerTotal,"\n"); LayerTotal:=LayerStats();;Read("aletheia/r2_yes/amalgam.g");; FFBuild:=AmBuild;; AmBuild:=function(arg) local r; r:=CallFuncList(FFBuild,arg); if r<>fail then FLayer(r.P,0,r.M,r.N,0);fi;return r;end;;for i in [1647,1670,183,184,182,190] do a:=AmSearchY(SmallGroup(128,i),4,5);od;Print("layer 512 ",LayerTotal,"\n");
QUIT;
