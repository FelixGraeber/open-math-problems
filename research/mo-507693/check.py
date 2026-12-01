"""Compare exact positive partial sums to an elliptic AGM and the gamma value."""
from decimal import Decimal
from fractions import Fraction
from math import comb, exp, fsum, gamma, log, pi, sqrt


def agm(a, b):
    for _ in range(12):
        a, b = (a + b) / 2, sqrt(a * b)
    return a


def sums(z, n):
    harmonic = [Fraction(0)]
    for j in range(1, 2*n + 1):
        harmonic.append(harmonic[-1] + Fraction(1, j))
    terms = [Fraction(comb(2*j, j) ** 3, 64**j) * z**j for j in range(n + 1)]
    return float(sum(terms)), float(sum(
        a * (harmonic[2*j] - harmonic[j]) for j, a in enumerate(terms)
    )), z ** (n+1) / (1-z)


if __name__ == "__main__":
    for z in (Fraction(1, 32), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)):
        n = 300
        F, G, tail_bound = sums(z, n)
        # Stable form of (1 - sqrt(1-z))/2.
        t = float(z) / (2 * (1 + sqrt(1-z)))
        U, V = 1/agm(1, sqrt(1-t)), 1/agm(1, sqrt(t))
        logq = -pi*V/U
        elliptic_G = U**2 * fsum([log(64/float(z)), logq])/6
        bound = Decimal(tail_bound.numerator) / Decimal(tail_bound.denominator)
        print(f"z={str(z):>4} F={F:.15f} G={G:.15f} AGM={elliptic_G:.15f} tail bound ≈ {bound:.1e}")
        assert abs(U**2-F) < 2e-14 and abs(elliptic_G-G) < 2e-14
        if z == Fraction(1, 4):
            gamma_F = sqrt(3) * gamma(1/3)**6/(4*2**(2/3)*pi**4)
            gamma_G = (log(256)-pi*sqrt(3))/6 * gamma_F
            print(f"     gamma={gamma_G:.15f} nome={exp(logq):.15f}")
            assert abs(gamma_G-G) < 2e-14 and abs(logq + pi*sqrt(3)) < 2e-14
