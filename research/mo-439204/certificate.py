"""A rigorous interval certificate for parameter monotonicity in MO-439204.

Requires python-flint==0.8.0. All comparisons below are strict Arb ball
comparisons and the tail bound is computed in exact rational arithmetic.
"""

from fractions import Fraction

from flint import arb, arb_series, ctx

ctx.prec = 96
ctx.cap = 3
order = 20
log_two = arb(2).log()
# The differentiated summands are bounded by 48*n**4 / 5**n for n >= 1.
# For n >= order+1 the ratio of consecutive bounds is below 1/4.
first_omitted = order + 1
assert Fraction(first_omitted + 1, first_omitted) ** 4 / 5 < Fraction(1, 4)
tail = Fraction(48 * first_omitted**4, 5**first_omitted) * Fraction(4, 3)
tail_ball = arb(tail.numerator) / tail.denominator


def second_derivative(left, level):
    """Enclose the first 20 terms on the full closed dyadic interval."""
    radius = arb(1) / (2 ** (level + 1))
    center = (2 * left + 1) * radius
    x = arb(center, radius)
    delta = arb_series([x, 1], prec=3)
    value = arb(0)
    for n in range(1, order + 1):
        nx = n * delta
        series = (log_two * nx).exp() * (1 + nx).rgamma()
        value += ((-1)**n * 2 * series[2]) / (10**n)
    return value


def check():
    queue = [(0, 0)]
    accepted = 0
    deepest = 0
    while queue:
        j, level = queue.pop()
        enclosure = second_derivative(j, level)
        if enclosure - tail_ball > arb(1)/1000:
            accepted += 1
            deepest = max(deepest, level)
            continue
        if level >= 20:
            raise ArithmeticError((j, level, enclosure))
        queue.extend([(2*j, level+1), (2*j+1, level+1)])
    # At x=1 the first derivative has an absolutely smaller tail majorant.
    end = arb_series([1, 1], prec=3)
    slope = arb(0)
    for n in range(1, order + 1):
        nx = n * end
        slope += (-1)**n * ((log_two * nx).exp() * (1 + nx).rgamma())[1] / (10**n)
    assert slope + tail_ball < -arb(3)/50
    print("Certified F'(1) < -3/50.")
    print(f"Certified F'' > 1/1000 on [0,1]: {accepted} dyadic cells, maximum depth {deepest}.")
    print(f"Absolute bound on the omitted terms: {tail}.")


if __name__ == "__main__":
    check()
