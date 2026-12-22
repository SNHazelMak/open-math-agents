Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-Length("cand_Q128.g")]},"../r8_yes/cand_128_1621.g"));;
Read(Concatenation(INPUT_FILENAME(){[1..Length(INPUT_FILENAME())-Length("cand_Q128.g")]},"twist.g"));;
Marking9:=function() return QTwist9(Marking8()); end;;
Candidate:=function() return Marking9()[1]; end;;
