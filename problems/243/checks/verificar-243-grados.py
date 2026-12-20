"""Cálculos exactos para la nota sobre el grado de las columnas inversas."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import accumulate, combinations, product
from math import gcd, lcm


def modular_columns():
    count = nonunits = 0
    for c, d in product(range(2, 11), range(11, 24)):
        C, D = [c], [d]
        for _ in range(10):
            a = D[-1] // C[-1] + 2
            C.append(a * C[-1] - D[-1])
            D.append(a * D[-1])
        for j in range(1, len(C)-1):
            X = C[j]
            assert (-D[j] - (C[j+1]-C[j])) % X == 0
            for i in range(j):
                y = -D[i]
                lhs = y * (y+X-C[i+1]) - (X-C[i]) * (-D[i+1])
                assert lhs == X * (D[i+1]-D[i])
                nonunits += gcd(X-C[i], X) > 1
                count += 1
    assert 0 < nonunits < count
    print(f"Identidades modulares: {count}, con divisor no invertible: {nonunits}")


# Sparse polynomials in X and y. No cancellation of common factors in P/Q.
ONE = {(0, 0): 1}


def add(p, q):
    out = defaultdict(int, p)
    for k, v in q.items():
        out[k] += v
    return {k: v for k, v in out.items() if v}


def mul(p, q):
    out = defaultdict(int)
    for (a, b), c in p.items():
        for (u, v), w in q.items():
            out[a+u, b+v] += c*w
    return {k: v for k, v in out.items() if v}


def shift(z):
    return add({(1, 0): 1}, {(0, 0): -z})


def ev(p, X, y):
    return sum(c * X**a * y**b for (a, b), c in p.items())


def curve_check(h):
    L = len(h)
    z = list(accumulate(h, initial=3))
    P, Q = [{(0, 1): 1}], [ONE]
    for r in range(L-1):
        p, q = P[-1], Q[-1]
        P.append(mul(p, add(p, mul(shift(z[r+1]), q))))
        Q.append(mul(shift(z[r]), mul(q, q)))
    # Numerators after clearing the same denominator in every product.
    degrees = set()
    for S in combinations(range(L), L//2):
        numerator = ONE
        for r in range(L):
            numerator = mul(numerator, P[r] if r in S else Q[r])
        assert max(a+b for a, b in numerator) <= 2**L-1
        d = max(b for a, b in numerator)
        assert d == sum(2**r for r in S) and d not in degrees
        degrees.add(d)

    B = max(h)
    for X, y in product([z[-1]+1, z[-1]+53], [-2, 1, 7]):
        t, v = F(y, X-z[0]), F(B, X-z[0])
        value, factor = F(y), F(1)
        for r in range(L):
            assert value == y*factor == F(ev(P[r], X, y), ev(Q[r], X, y))
            value *= 1 + (value-h[r])/(X-z[r])
            factor *= 1 + (t*factor-F(h[r], B)*v)/(1-F(z[r]-z[0], B)*v)
    return len(degrees)


def affine(r, steps):
    slopes, values = [r], [F(1)]
    for _ in range(steps):
        A = slopes[-1]
        slopes.append(A * (1+A))
        values.append(values[-1] * (1+A)**2)
    scale = lcm(*(x.denominator for x in values))
    h = [int(x*scale) for x in values]
    assert all(v > 0 and v == x*scale for v, x in zip(h, values))
    u, v = F(h[1], h[0]), F(h[2], h[1])
    assert ((1+u)**2+u-v)/(2*(1+u))-1 == r
    for i, A in enumerate(slopes[:-1]):
        p, q = A.numerator, A.denominator
        assert q == r.denominator**(2**i)
        assert h[i] % q**2 == h[i+1] % (p+q)**2 == 0
        assert (p+q)**2 * h[i] == q**2 * h[i+1]
        if i >= 1 and r:
            assert 4 * 2**(2**(i-1)) <= 3 * (q+p)
            assert h[i+1] >= 2**(2**i)
    assert (len(set(h)) == 1) == (r == 0)


if __name__ == "__main__":
    modular_columns()
    total = sum(curve_check(h) for h in product((1, 4), repeat=5))
    print(f"Productos de polinomios en 32 ventanas: {total}")
    inputs = {F(p, q) for p, q in product(range(-19, 20), range(1, 14)) if p != -q}
    for r in sorted(inputs):
        affine(r, 7)
    print(f"Tramos afines de siete pasos: {len(inputs)}")
