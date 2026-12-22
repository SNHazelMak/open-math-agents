ORDERS := Filtered([231..300], n -> not n in [256]);; ORDERS := Filtered(ORDERS, n -> not n in [64,128] or 'c' = 'd');;
OUT := "O3_ver2_lem_c.out";;
Read("O3_ver2_lemlib.g");
