"""Check the two numerical identities using independent coefficients, roots and quadrature."""
import cmath
from fractions import Fraction
from math import prod, tau


def hypergeometric(k, c):
    p = k - 1
    term = total = Fraction(1)
    for n in range(30):
        term *= Fraction(prod(p * n + c + j for j in range(p)),
                         k * prod(k * n + k + j for j in range(1, k)))
        total += term
    return float(total)


def roots(k):
    zs = [1.25 * cmath.exp(1j * tau * (j + 0.237) / k) for j in range(k)]
    for _ in range(100):
        updates = [(z**k-z+1)/prod(z-w for j,w in enumerate(zs) if j != i)
                   for i,z in enumerate(zs)]
        zs = [z-d for z,d in zip(zs,updates)]
        if max(map(abs,updates)) < 3e-15:
            break
    assert max(abs(z**k-z+1) for z in zs) < 3e-14
    return zs


def simpson(f, n=8192):
    total = f(0) + f(1)
    for i in range(1,n):
        total += (4 if i % 2 else 2) * f(i/n)
    return total / (3*n)


for k in range(3,13):
    p = k-1
    denominator = lambda u: 1-u**p*(1-u)
    raw_a = hypergeometric(k,p-1) / (p*(p-1))
    raw_b = hypergeometric(k,p) / k
    integral_a = simpson(lambda u: (p-k*u)*u**(p-2)/denominator(u))
    integral_b = simpson(lambda u: u**p/denominator(u))
    zs = roots(k)
    logs_a = -sum(z*cmath.log(1-z) for z in zs)
    logs_b = -sum(cmath.log(1-z)/(p*z-k) for z in zs)
    error = max(abs(raw_a-integral_a),abs(raw_b-integral_b),
                abs(raw_a-logs_a),abs(raw_b-logs_b))
    assert error < 2e-13
    print(f"k={k:2d}  I_A={raw_a:.12f}  I_B={raw_b:.12f}  max diff={error:.2g}")
