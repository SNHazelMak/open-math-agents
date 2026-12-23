Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-8]},"extension.g"));;
Candidate:=function()
 return EETwist(EEAction(0,2,0,0,[2,3]),[3,2,0],
   [2,71,9,2,2,163,115,19,82,44,0,224,68,1,4])[1];
end;;
