src:=StringFile("../g17/P7_check_orbits.g");;
src:=ReplacedString(src,"P7","P8");;
src:=ReplacedString(src,"1024","2048");;
src:=ReplacedString(src,"if not P8Range(i)","if m=7 and i>=170 and i<=178 and z=[8,2] then Print(\"TIE \",[m,i,z],\"\\n\"); return; fi; if not P8Range(i)");;
Read(InputTextString(src));
