"""Independent finite checks for the A344409 counterexample. Uses Python 3 only."""

from math import gcd, isqrt


def unit_index(conductor):
    previous, current = 0, 1
    for n in range(1, conductor**2 + 2):
        if current == 0:
            return n
        previous, current = current, (previous + current) % conductor
    raise AssertionError("No return to a scalar inside the finite group")


def residue_units(conductor):
    """Count units of Z[phi]/f using the quadratic norm determinant."""
    return sum(
        gcd(a * a + a * b - b * b, conductor) == 1
        for a in range(conductor)
        for b in range(conductor)
    )


def reduced_cycles(discriminant):
    """Gauss cycles of primitive reduced quadratic irrationals (b+sqrt(D))/q."""
    root = isqrt(discriminant)
    successor = {}
    for a in range(1, root + 1):
        q = 2 * a
        for b in range(root + 1):
            # alpha > 1 and -1 < alpha' < 0. D is a nonsquare.
            if q > b and (q - b) ** 2 > discriminant:
                continue
            if (q + b) ** 2 < discriminant:
                continue
            difference = b * b - discriminant
            if difference % (4 * a) or gcd(gcd(a, b), difference // (4 * a)) != 1:
                continue
            next_b = ((root + b) // q) * q - b
            next_q = (discriminant - next_b * next_b) // q
            successor[b, q] = next_b, next_q
    cycles = []
    while successor:
        start = next(iter(successor))
        point, length = start, 0
        while point in successor:
            point = successor.pop(point)
            length += 1
        assert point == start
        cycles.append(length)
    return sorted(cycles)


for conductor, expected_index, expected_quotient, expected_class in [
    (45, 60, 60, 1),
    (90, 60, 180, 3),
]:
    totient = sum(gcd(i, conductor) == 1 for i in range(conductor))
    units = residue_units(conductor)
    quotient, remainder = divmod(units, totient)
    assert remainder == 0
    index = unit_index(conductor)
    class_number, remainder = divmod(quotient, index)
    assert remainder == 0
    assert (index, quotient, class_number) == (expected_index, expected_quotient, expected_class)
    discriminant = 5 * conductor**2
    cycles = reduced_cycles(discriminant)
    assert len(cycles) == class_number
    print(f"D={discriminant}, f={conductor}, local unit quotient={quotient}, "
          f"global unit index={index}, class number={class_number}, cycle lengths={cycles}")

assert 40500 == 4 * 10125 == 2**2 * 3**4 * 5**3
