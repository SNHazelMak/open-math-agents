SizeScreen([4000,24]);; LoadPackage("smallgrp");; start9:=Runtime();; cap9:=380000;;
Read("diagnose.g");; n9:=0;; for f9 in ["128_1621","256_53064"] do if Runtime()-start9>cap9 then break; fi; Read(Concatenation("../r8_yes/cand_",f9,".g")); Check9(Marking8()); n9:=n9+1; od; Print("VISITED ",n9," ",Runtime()-start9,"\n");
QUIT;
