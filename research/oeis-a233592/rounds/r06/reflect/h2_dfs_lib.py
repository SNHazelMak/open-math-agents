from math import gcd
def split(n):
    c=1;u=n;p=2
    while p*p<=u:
        while u%(p*p)==0: u//=p*p; c*=p
        p+=1
    return c,u
