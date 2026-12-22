ORDERS := [1..150];; ORDERS := Filtered(ORDERS, n -> not n in [64,128] or 'a' = 'd');;
OUT := "O3_ver2_lem_a.out";;
Read("O3_ver2_lemlib.g");
