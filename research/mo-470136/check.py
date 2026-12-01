"""Independent numerical checks for the exact probability and its high-frequency limit."""
from math import cos, exp, fsum, log, log1p, pi, sin, sqrt
from random import Random


def midpoint(f, n):
    return fsum(f((i + 0.5) / n) for i in range(n)) / n


def quadrature(a, b):
    def f(t):
        u = 32 * t
        r = exp(-u)
        return 0.5 * log1p(max(0, r * r + 2 * r * cos(b * u / a)))
    return 12 * 32 / (pi * a) ** 2 * midpoint(f, 200_000)


def simulate(a, b, trials, seed):
    rng = Random(seed)
    hits = 0
    for _ in range(trials):
        p, q = sorted([rng.random(), rng.random()])
        x, y, z = sorted([sin(pi * p), sin(pi * (q - p)), sin(pi * (1 - q))])
        hits += abs(x ** complex(a, b) + y ** complex(a, b)) >= z ** a
    return hits / trials


def logsine_limit():
    # A cubic substitution removes the integrable logarithmic endpoint singularity.
    def f(t):
        v = pi * t ** 3 / 6
        return pi * t ** 2 / 2 * log(2 * sin(v)) ** 2
    return 12 / pi ** 3 * midpoint(f, 100_000)


if __name__ == "__main__":
    trials = 100_000
    for a, b in [(a, b) for a in (1, 2) for b in (0, 1, 10, 100)]:
        predicted = quadrature(a, b)
        observed = simulate(a, b, trials, 20261201)
        sigma = sqrt(max(0, predicted * (1 - predicted)) / trials)
        assert abs(observed - predicted) < 6 * sigma + 1e-7
        print(f"a={a} b={b} integral={predicted:.9f} simulation={observed:.5f}")
    numerical = logsine_limit()
    assert abs(numerical - 7 / 18) < 1e-11
    print(f"limiting coefficient={numerical:.13f} exact=7/18")
