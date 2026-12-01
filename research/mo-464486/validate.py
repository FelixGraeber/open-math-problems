"""Exact hit counts for the lazy simple random walk, with optimal yes/no feedback."""
from functools import cache
from math import gcd


def _canonical(weights):
    if not any(weights):
        return 0, ()
    first = next(i for i, count in enumerate(weights) if count)
    last = len(weights) - next(i for i, count in enumerate(reversed(weights)) if count)
    positive_interval = weights[first:last]
    factor = gcd(*positive_interval)
    scaled = tuple(count // factor for count in positive_interval)
    return factor, min(scaled, scaled[::-1])


def value(rounds, weights, greedy=False):
    if rounds == 0:
        return 0
    factor, shape = _canonical(weights)
    return factor * normalized(rounds, shape, greedy) if factor else 0


@cache
def normalized(rounds, weights, greedy):
    next_counts = [0] * (len(weights) + 2)
    for i, count in enumerate(weights):
        for step in range(3):
            next_counts[i + step] += count
    restart_score = 3 ** (rounds - 1) + value(rounds - 1, (1,), greedy)
    mode = max(next_counts)
    scores = []
    for j, count in enumerate(next_counts):
        if count == 0 or (greedy and count < mode):
            continue
        missed = list(next_counts)
        missed[j] = 0
        scores.append(count * restart_score + value(rounds - 1, missed, greedy))
    return max(scores)


if __name__ == "__main__":
    print("N   optimal   best greedy   denominator")
    for n in range(1, 9):
        print(n, value(n, (1,)), value(n, (1,), True), 3**n)
