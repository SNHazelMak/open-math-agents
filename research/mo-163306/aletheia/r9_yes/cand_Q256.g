Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-Length("cand_Q256.g")]},"../r8_yes/cand_256_53064.g"));;
Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-Length("cand_Q256.g")]},"twist.g"));;
Marking9:=function() return QTwist9(Marking8()); end;;
Candidate:=function() return Marking9()[1]; end;;
