"""Finite checks for the record cost, reduction potential and factor bound.

All quantities in this file are integers or Fractions. The last part models
positive log-prime sizes by integers, which makes the product check exact.
"""

from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod
from random import Random


def cost(r, x, y, k):
    return min(max(0, y - r), max(0, y - x - k))


def check_levels():
    # Coprime endpoints, independently of the tail identities.
    cases = large = 0
    for u in range(6, 301, 6):
        for x in range(max(1, u - 14), u - 1):
            for y in range(u, u + 15):
                if y == u + 1 or gcd(x, y) != 1:
                    continue
                assert y - x >= 5
                for r in range(x, u):
                    assert cost(r, x, y, 4) >= 1
                    cases += 1
    # Long jumps crossing several levels and non-record steps between records.
    rng = Random(243)
    for p, q in combinations((5, 7, 11, 13, 17, 19, 23), 2):
        period = 6 * p * q
        u, = (i for i in range(0, period, 6) if (i - 1) % p == 0 and (i + 1) % q == 0)
        for k, step, residue in ((4, period, u), (2, 2 * p, p)):
            x = start = record = rng.randrange(1, period) * p * q + 1
            total = 0
            for _ in range(1500):
                while True:
                    distance = rng.choice((4, 5, 12, 4 * period))
                    y = max(1, x + rng.randint(-distance, distance))
                    if gcd(x, y) == gcd(y, p * q) == 1:
                        break
                new = max(record, y)
                passed = (new - residue) // step - (record - residue) // step
                paid = cost(record, x, y, k)
                assert passed <= paid
                total += paid
                assert new < start + step * (1 + total)
                large += passed > 1
                x, record = y, new
    assert large > 0
    print("Record crossings:", cases, "local triples,", large, "multi-level jumps")


def check_potential():
    steps = 0
    for p, v, a in product(range(1, 21), range(1, 32), range(2, 26)):
        q = a * p - v
        if q <= 0 or gcd(p, v) != 1:
            continue
        k = gcd(q, a * v)
        v_next = a * v // k
        assert gcd(p, q // k) == 1
        for t in (2, 6, 12, 25, 30, 180, 5040):
            old = gcd(v, t)
            new = k * gcd(v_next, t)
            # Stronger numerical test with the entire gcd of a and T.
            assert new % (old * gcd(a, t)) == 0
            steps += 1
    print("Potential divisibilities:", steps)


def check_telescoping():
    tested = skipped = 0
    for d in (Fraction(2, 3), Fraction(4, 5), Fraction(1), Fraction(3, 2)):
        for terms in combinations(product((1, 2, 3, 4), (1, 2, 4, 8, 16, 32)), 3):
            values = sorted(((e + 1) * x, x, e) for e, x in terms)
            if any(w > d * (x + y) for (w, x, _), (_, y, _) in combinations(values, 2)):
                continue
            gain = prod(max(1, (e + 1) / d - 1) for _, _, e in values)
            active = [(w, x, e) for w, x, e in values if e + 1 > 2 * d]
            if active:
                end = max(w for w, _, _ in values) / d
                assert gain * active[0][1] <= end
            else:
                assert gain == 1
            skipped += len(active) < len(values)
            tested += 1
    assert skipped > 0 and tested > skipped
    print("Telescoping products:", tested, "including", skipped, "with zero-cost entries")


if __name__ == "__main__":
    check_levels()
    check_potential()
    check_telescoping()
