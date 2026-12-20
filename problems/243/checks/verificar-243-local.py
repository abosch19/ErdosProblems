"""Una columna sin puntos racionales y una órbita concreta. Aritmética exacta."""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod


def check_column(n, row):
    x, y, z = row
    assert (x*x - 5625) % n == 0
    assert (y*(y+625) - 700*x) % n == 0
    assert (z*(z+700) - 5600*y) % n == 0


def solve(n):
    squares = {}
    targets = {a % n for a in (217, -31, -7, -23)}
    for t in range(n):
        r = (t*t) % n
        if r in targets:
            squares[r] = t
            break
    for x, y, scale, d in ((75, 75, 50, 217), (75, -700, 350, -31),
                           (-75, -100, 250, -7), (-75, -525, 350, -23)):
        if d % n in squares:
            row = (x, y, scale*squares[d % n] - 350)
            check_column(n, row)
            return row
    raise AssertionError(n)


def crt(moduli, residues):
    assert len(moduli) == len(residues)
    M = prod(moduli)
    r = sum(a*(M//n)*pow(M//n, -1, n)
            for a, n in zip(residues, moduli, strict=True)) % M
    assert all((r-a) % n == 0 for a, n in zip(residues, moduli, strict=True))
    return r


def primes(n):
    result = []
    for p in range(2, isqrt(n)+1):
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
    if n > 1:
        result.append(n)
    return result


offsets = [-159201, -2401, -1, 19999, 20287]
pairs = list(combinations(offsets, 2))
want = {2, 3, 5, 7, 71, 79, 199, 317, 709}
assert {p for x, y in pairs for p in primes(y-x)} == want
assert {gcd(x, y) for x, y in pairs} == {1, 7, 49}
assert all(x % 7 == y % 7 == 0 for x, y in pairs if (y-x) % 7 == 0)
assert 14**2 < 217 < 15**2
for p in range(2, 2000):
    if primes(p) == [p]:
        solve(p)
for n in [2**12, 7**5, 31**3, 3**8, 5**6]:
    solve(n)
print("Raíces simultáneas para los primos < 2000 y cinco potencias primas")

K = 4*4975*125*3
m = 1
A, t = 150*m+K*m*m, 75+K*m
assert t*t == 75**2 + K*A and A % 7 == 6 and K % 7 == 3
c = [3*A*A+x for x in offsets]
assert all(gcd(x, y) == 1 for x, y in combinations(c, 2))
jumps = [y-x for x, y in zip(c, c[1:])]
assert jumps == [32*b for b in (4900, 75, 625, 9)]
factors = [491, 267749, 1270861]
assert prod(factors) == c[3] and all(primes(p) == [p] for p in factors)
# The quadratic formula for a given row works whenever that row's radicand
# has a root. The CRT combines whole triples, not a single common radicand.
triples = [solve(p) for p in factors]
x, y, z = (crt(factors, entries) for entries in zip(*triples))
check_column(c[3], (x, y, z))
columns = [
    [jumps[0]],
    [32*350*3*A*pow(49, -1, c[1]), jumps[1]],
    [16*(t-75), 32*125*3*A, jumps[2]],
    [32*z, 32*y, 32*x, jumps[3]],
]
for j, Y in enumerate(columns):
    assert Y[j] == jumps[j]
    for i in range(j):
        assert (Y[i]*(Y[i]+c[j]-c[i+1]) - (c[j]-c[i])*Y[i+1]) % c[j] == 0
d = d0 = crt(c, [-Y[0] for Y in columns]+[0])+prod(c)
parts = Fraction()
last = 0
for i in range(7):
    height, following = c[min(i, 4)], c[min(i+1, 4)]
    for j in range(i, 4):
        assert (d + columns[j][i]) % c[j] == 0
    a, rem = divmod(d+following, height)
    assert rem == 0 and a > last
    if i < 4:
        assert gcd(height, d) == 1
    else:
        assert d % height == 0
    if i > 4:
        assert a == last*last-last+1
    parts += Fraction(1, a)
    d *= a
    assert parts + Fraction(following, d) == Fraction(c[0], d0)
    last = a
print(f"Órbita acoplada con m=1, C₀={c[0]}, D₀={d0}")
