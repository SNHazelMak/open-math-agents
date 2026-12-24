SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
Read("aletheia/r2_yes/amalgam.g");; FFBuild:=AmBuild;; fs:=FInit();; AmBuild:=function(arg) local r; r:=CallFuncList(FFBuild,arg); if r<>fail then Assert(0,IdGroup(r.M)=IdGroup(r.N)); FCheck(r.P,IdGroup(r.M),r.M,r.N,fs);fi;return r;end;; st0:=Runtime();; for i in [1044,1045,1076,1647,1621,1740,1670,183,184,560,696,111,23,158,170,171,172,179,182,187,190] do if Runtime()-st0>445000 then break;fi; a:=AmSearchY(SmallGroup(128,i),4,5); Print("base ",i," built ",a.built,"\n");od; Print(fs,"\n");
QUIT;
