"""Backward rho from the tail: does rho hit 2 for an integer q?"""
from fractions import Fraction as F

def search(depth, bound):
    # digits[0] is the last pre-tail digit t = b_{N-1}, then earlier digits
    hits = []
    def rec(digits):
        if len(digits) == depth:
            # solve for q such that after `depth` backward steps rho=2
            # Use polynomial: carry tau, nu as linear in q? 
            # nu and tau are rational functions of q. Set rho=2 and clear denominators.
            # Represent tau = (A + B q)/D, nu = (C + E q)/D with common structure.
            # Easier: for each t=digits[0], loop q>t and run backward, see if rho==2.
            t = digits[0]
            for q in range(t + 1, bound + 1):
                tau, nu = F(q), F(q)
                ok = True
                for b in digits:
                    if nu == 0:
                        ok = False
                        break
                    rho = tau / nu
                    # previous
                    tau_p = b * (2 - rho)
                    nu_p = b * b * (1 + tau - nu) / nu
                    tau, nu = tau_p, nu_p
                if ok and nu != 0 and tau / nu == 2 and tau > 0 and nu > 0:
                    hits.append((digits, q, str(tau), str(nu)))
                    if len(hits) >= 5:
                        return
            return
        lo = 1
        hi = digits[-1] if digits else bound
        # nondecreasing toward the tail: earlier digits <= later digits
        # digits are stored tail-adjacent first, so next digit (earlier in time) <= digits[-1]
        for b in range(lo, hi + 1):
            rec(digits + [b])
            if len(hits) >= 5:
                return
    rec([])
    print("depth", depth, "bound", bound, "hits", hits)

if __name__ == "__main__":
    search(2, 40)
    search(3, 25)
