# P7 §§1,3 with log target 11, hence n <= 8.
src:=StringFile("../g17/P7_check.g");;
src:=ReplacedString(src,"P7","P8");;
src:=ReplacedString(src,"o:=10-m","o:=11-m");;
src:=ReplacedString(src,"ZList(7)","ZList(8)");;
src:=ReplacedString(src,"1024*","2048*");;
Read(InputTextString(src));
