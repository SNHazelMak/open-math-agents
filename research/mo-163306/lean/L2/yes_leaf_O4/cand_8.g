Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-Length("cand_8.g")]},"strict.g"));
Candidate:=function()
 # Control: isolate the mixed-line square correction from the v^2 change.
 return O4Strict([5,5,4,2,6,2,6,1,8,6,16,10,1,0,16,1,2,0,0,2,4],
                 [0,0,0,0,0,0,0,0,0,0,0,3,0,0]);
end;;
