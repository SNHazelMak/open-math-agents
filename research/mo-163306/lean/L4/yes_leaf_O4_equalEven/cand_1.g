# EE1 with v=t^2 d, not t^2: N/J cyclic.
Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-8]},"extension.g"));;
Candidate:=function()
 return EEBuild(EEFamily(2),[2,6]);
end;;
