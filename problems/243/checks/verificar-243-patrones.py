"""Alturas repetidas, elevación, suma prescrita y grados. Solo enteros y fracciones."""
from fractions import Fraction as F
from itertools import accumulate, product
from math import gcd, isqrt, prod


def chain(c, p):
    """Encuentra una cadena de raíces simples módulo p y la eleva a p^e."""
    visits = [i for i in range(len(c)-1) if c[i] == p]
    e = c.count(p)
    if not visits:
        return [0]*len(c)

    def back(i, tail):
        if i < 0:
            return tail
        candidates = [-c[i+1] % p] if c[i] == p else range(1, p)
        for t in candidates:
            if (t*(t+c[i+1])-c[i]*tail[0]) % p or (2*t+c[i+1]) % p == 0:
                continue
            row = back(i-1, [t]+tail)
            if row:
                return row
        return None

    w = back(visits[-1], [0]*(len(c)-1-visits[-1]))
    assert w is not None
    for i in range(visits[-1], -1, -1):
        t = w[i]
        for b in range(1, e):
            f = t*(t+c[i+1])-c[i]*w[i+1]
            assert f % p**b == 0
            correction = -(f//p**b)*pow(2*t+c[i+1], -1, p) % p
            t += correction*p**b
        w[i] = t
    assert all((w[i]+c[i+1]) % p == 0 for i in visits)
    assert w[-1] == 0
    assert all((w[i]*(w[i]+c[i+1])-c[i]*w[i+1]) % p**e == 0 for i in range(len(c)-1))
    return w


def common_residues(c):
    M = prod(c)
    w = [0]*len(c)
    for p in sorted(set(c)):
        assert p > 2 and all(p % i for i in range(2, isqrt(p)+1))
        modulus = p**c.count(p)
        weight = (M//modulus)*pow(M//modulus, -1, modulus)
        w = [(a+weight*t) % M for a, t in zip(w, chain(c, p), strict=True)]
    assert w[-1] == 0
    for i in range(len(c)-1):
        assert (w[i]+c[i+1]) % c[i] == 0
        assert (w[i]*(w[i]+c[i+1])-c[i]*w[i+1]) % M == 0
    return w


def prescribed_prefix(target, prefix, c, residue, room):
    out = list(prefix)
    rem = target-sum((F(1, d) for d in out), F())
    assert rem > 0
    b = out[-1] if out else 0
    while rem > F(1, b+1):
        b += 1
        rem -= F(1, b)
        out.append(b)
    while rem.numerator != 1:
        q = (rem.denominator+rem.numerator-1)//rem.numerator
        rem -= F(1, q)
        out.append(q)
    q = rem.denominator
    C, M = c[0], prod(c)
    h = C.bit_length()
    t = h+(4*M).bit_length()+room
    d = 2*M + residue*pow(q*2**t, -1, M) % M
    if d % 2 == 0:
        d += M
    D = q*d*2**t
    assert D % M == residue and 2*M <= d < 4*M and d % 2
    k = (C*pow(d, -1, 2**h)-1) % 2**h + 1
    ell, rest = divmod(k*d-C, 2**h)
    assert rest == 0 and 0 < ell < d
    fractions = []
    for num, den in ((2**t-k, q*2**t), (ell, q*d*2**(t-h))):
        for i in range(num.bit_length()):
            if (num >> i) & 1:
                assert den % 2**i == 0
                fractions.append(den//2**i)
    assert len(fractions) >= t-h and min(fractions) > q and max(fractions)*C < D
    out.extend(sorted(fractions))
    assert all(x < y for x, y in zip(out, out[1:]))
    assert sum(F(1, x) for x in out)+F(C, D) == target
    return out, D


def actual(c, w, start, last):
    d = start
    M = prod(c)
    parts = F()
    denominators = []
    for i, height in enumerate(c):
        assert (d-w[i]) % M == 0
        nxt = c[min(i+1, len(c)-1)]
        a, r = divmod(d+nxt, height)
        assert r == 0 and a > last
        if i < len(c)-1:
            assert gcd(d, height) == 1
        else:
            assert d % height == 0
        parts += F(1, a)
        denominators.append(a)
        M //= height
        d *= a
        assert parts+F(nxt, d) == F(c[0], start)
        last = a
    assert d//c[-1]+1 == last*last-last+1
    return denominators


def small_exhaustion():
    # Exhaust the residue classes for all triples of small composite heights.
    total = valid = 0
    for c in product(range(1, 7), repeat=3):
        M = prod(c)
        for r in range(M):
            total += 1
            def admissible(d):
                for i in range(len(c)):
                    a, rem = divmod(d+c[min(i+1, len(c)-1)], c[i])
                    if rem:
                        return False
                    d *= a
                return True
            ok = admissible(r+M)
            assert all(admissible(r+k*M) == ok for k in (0, 2, 5))
            valid += ok
    print(f"Clases de denominadores en 216 ternas: {valid} válidas de {total}")


def degree():
    tests = 0
    for m in range(2, 35):
        for k in (1, 2):
            jumps = [(3**m*100+3**(m-1-i))**k for i in range(m)]
            z = list(accumulate(jumps, initial=0))
            for j in range(1, m):
                scale = 3**(k*(m-1-j))
                assert jumps[j] % scale == 0 and jumps[j]//scale % 3
                for i in range(j):
                    displacement = z[j]-z[i]
                    assert displacement % (scale*3**k) == 0
                    assert displacement//(scale*3**k) % 3
                if k == 2:
                    v = jumps[j-1]*jumps[j]//scale**2
                    root = isqrt(v)
                    assert root*root == v and root % 3 == 0 and root % 9
                tests += 1
    print(f"Hipótesis del criterio de grado: {tests} columnas")


for terminal in (349, 277):
    heights = [241, 277, 241, 313, 241, 277, 313, terminal]
    w = common_residues(heights)
    assert [b-a for a, b in zip(heights, heights[1:])][:6] == [36, -36, 72, -72, 36, 36]
    a = actual(heights, w, w[0]+prod(heights), 0)
    print(f"Alturas {heights}, residuo de D₀ módulo el producto = {w[0]}, a₀ = {a[0]}")
    for target, prefix in ((F(1), []), (F(31, 12), [1, 2]), (F(17, 26), [2, 9])):
        for room in (0, 11, 64):
            out, D = prescribed_prefix(target, prefix, heights, w[0], room)
            assert len(out) >= room and out[:len(prefix)] == prefix
            actual(heights, w, D, out[-1])
print("18 inserciones con suma prescrita, incluidas alturas terminales repetidas")
small_exhaustion()
degree()
