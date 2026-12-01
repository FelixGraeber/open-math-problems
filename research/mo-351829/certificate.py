"""Integer certificate for the six integrals in MathOverflow 351829."""
from fractions import Fraction

STEP = 32
PREC = 1 << 100
POWERS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (2, 1)]


def ceil_div(n, d):
    return -((-n) // d)


def exp_bounds(n):
    """Integer endpoints for PREC * exp(-n / STEP**4), for nonnegative n."""
    assert n >= 0
    denom = STEP**4 * 128
    if n >= denom:
        return (0, 1)
    lo, hi = 0, PREC
    for k in range(30, 0, -1):
        lo, hi = PREC - ceil_div(n * hi, denom * k), PREC - (n * lo // (denom * k))
    for _ in range(7):
        lo, hi = lo * lo // PREC, ceil_div(hi * hi, PREC)
    return lo, hi


def integrate():
    sums = [[0, 0] for _ in POWERS]
    for i in range(-4 * STEP, 4 * STEP + 1):
        for j in range(-4 * STEP, 4 * STEP + 1):
            r, s = i - STEP, j - STEP
            n = i**4 + j**4 + (STEP**2 // 8) * (16*r*r - 16*r*s + 5*s*s)
            a, b = exp_bounds(n)
            for (p, q), acc in zip(POWERS, sums):
                weight = (i - 2*j)**p * (8*i - 3*j)**q
                acc[0] += min(weight*a, weight*b)
                acc[1] += max(weight*a, weight*b)
    result = []
    for (p, q), (lo, hi) in zip(POWERS, sums):
        denom = PREC * STEP**2 * STEP**p * (8*STEP)**q
        err = Fraction(1, 2**38)
        result.append((Fraction(lo, denom)-err, Fraction(hi, denom)+err))
    return result


def mul(*xs):
    lo = hi = Fraction(1)
    for a, b in xs:
        corners = (lo*a, lo*b, hi*a, hi*b)
        lo, hi = min(corners), max(corners)
    return lo, hi


if __name__ == '__main__':
    Z, U, K, UU, UK, UUK = integrate()
    T = [
        mul(Z, Z, UUK),
        mul((-1, -1), Z, UU, K),
        mul((-2, -2), Z, U, UK),
        mul((2, 2), U, U, K),
    ]
    lo = sum(a for a, _ in T)
    hi = sum(b for _, b in T)
    assert Z[0] > 0 and lo > 0
    for name, (a, b) in zip(('Z','U','K','UU','UK','UUK','T'), [Z,U,K,UU,UK,UUK,(lo,hi)]):
        lower = a * 10**7
        upper = b * 10**7
        print(name, lower.numerator // lower.denominator, ceil_div(upper.numerator, upper.denominator))
    answer = -hi / Z[0]**3, -lo / Z[1]**3
    assert Fraction(-49, 10000) < answer[0] <= answer[1] < Fraction(-47, 10000)
    print('Certified: -49/10000 < u^T A u < -47/10000.')
