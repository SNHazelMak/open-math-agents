from check import F, conj, div, floor, mul, scale


for k, a, q, ratio in [(23540, 153, 535, F(7, 2)), (2, 1, 32, F(24))]:
    eps = (1+F(q, 2), ratio/2)
    alpha = (F(q, 2), ratio/2)
    assert ratio*ratio*k == q*(q+4)
    power = eps
    A, C, B, D = a, 1, a, 0
    print(k, q, 'M', q/ratio)
    for i in range(1, 5):
        x = scale(div(conj((B, D)), conj((A, C)), k), -1)
        b = floor(x, k)
        beta = scale(div((A, C), conj((A, C)), k), (-1)**i)
        print(i, 'U', A, C, 'b', b, 'trace', 2*x[0], 'power', beta == power)
        if k == 23540:
            assert b == [357, 401, 535, 805][i-1]
            if i in (2, 3):
                assert beta == power
            if i == 3:
                assert x == scale(alpha, F(1604, 1605))
        else:
            assert b == [2, 4, 4, 4][i-1]
            assert all(z.denominator == 1 for z in mul((A, C), alpha, k))
        A, B, C, D = b*A+B, b*A, b*C+D, b*C
        power = mul(power, eps, k)
