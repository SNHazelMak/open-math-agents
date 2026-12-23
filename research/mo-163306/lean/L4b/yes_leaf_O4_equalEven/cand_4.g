Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-8]},"extension.g"));;
Candidate:=function()
 return EETwist(EEAction(0,2,0,0,[2,3]),[2,2,0],
   [0,64,12,8,4,176,112,20,16,36,0,176,68,4,4])[1];
end;;
