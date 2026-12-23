Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-8]},"extension.g"));;
Candidate:=function()
 return EETwist(EEAction(0,2,0,0,[2,3]),[3,2,0],
   [0,68,8,0,0,160,112,16,80,44,0,160,68,0,4])[1];
end;;
