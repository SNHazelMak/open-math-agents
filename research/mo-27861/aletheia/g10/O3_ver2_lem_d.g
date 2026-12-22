ORDERS := [64,128,192];; ORDERS := Filtered(ORDERS, n -> not n in [64,128] or 'd' = 'd');;
OUT := "O3_ver2_lem_d.out";;
Read("O3_ver2_lemlib.g");
