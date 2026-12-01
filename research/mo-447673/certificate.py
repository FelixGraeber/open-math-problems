"""Eliminate sign choices exactly; certify a square-free degree-eight example modulo 101."""
from collections import defaultdict

def eliminate(shifts, coefficients):
    terms = {(1 << j, 0): c for j, c in enumerate(coefficients)}
    for j in range(len(shifts) - 1, 0, -1):
        result = defaultdict(int)
        for (u, e), a in terms.items():
            for (v, f), b in terms.items():
                partial = {e+f: a*b*(-1 if v & (1 << j) else 1)}
                for k, shift in enumerate(shifts):
                    if u & v & (1 << k):
                        expanded = defaultdict(int)
                        for power, coeff in partial.items():
                            expanded[power+1] += coeff
                            expanded[power] -= shift*coeff
                        partial = expanded
                for power, coeff in partial.items():
                    result[u ^ v, power] += coeff
        terms = {k: c for k, c in result.items() if c}
    assert all(mask == 0 for mask, _ in terms)
    return [terms.get((0, k), 0) for k in range(1+max(e for _, e in terms))]

def trim_mod(a, p):
    a = [x % p for x in a]
    while a and not a[-1]:
        a.pop()
    return a

def gcd_mod(a, b, p):
    a, b = trim_mod(a,p), trim_mod(b,p)
    while b:
        while len(a) >= len(b):
            c = a[-1] * pow(b[-1], -1, p) % p
            shift = len(a)-len(b)
            for k, v in enumerate(b):
                a[k+shift] -= c*v
            a = trim_mod(a,p)
        a, b = b, a
    return [(x*pow(a[-1],-1,p)) % p for x in a] if a else []

if __name__ == '__main__':
    shifts = [0, 1, 2, 3, 4]
    coefficients = [1, 1, 1, 1, 1]
    p = eliminate(shifts, coefficients)
    derivative = [k*c for k,c in enumerate(p) if k]
    print('Constant coefficient first:',p)
    print('GCD with derivative modulo 101:',gcd_mod(p,derivative,101))
    assert len(p) == 9 and p[-1] % 101 and gcd_mod(p,derivative,101) == [1]
