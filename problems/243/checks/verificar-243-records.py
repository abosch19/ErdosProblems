"""Pruebas finitas de los lemas de las notas sobre récords e intervalos.

No demuestran las afirmaciones asintóticas. Solo usan la biblioteca estándar.
"""
from fractions import Fraction
from itertools import product, combinations
from math import gcd, prod


def primes_in(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def val(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def finite_checks():
    totals = [0, 0, 0, 0]
    # Se permiten multiplicadores repetidos y de orden arbitrario. Los lemas
    # de divisibilidad no necesitan la hipótesis de crecimiento.
    for den in (1, 6, 25):
        for a in product((2, 3, 4, 5, 6, 9, 10), repeat=5):
            x = Fraction(5*den+1, den)
            D = den
            G = [1]
            v = [den]
            p = [x.numerator]
            for i, ai in enumerate(a):
                q = ai*p[-1]-v[-1]
                x -= Fraction(1, ai)
                D *= ai
                p.append(x.numerator)
                v.append(x.denominator)
                G.append(D//v[-1])
                assert G[-1] == G[-2]*gcd(q, ai**2)
                totals[0] += 1
            R = [max(p[:i+1]) for i in range(len(p))]
            for m in range(1, len(a)):
                entries = [den, *a[:m]]
                marked = set()
                keep = []
                for prime in primes_in(prod(entries)):
                    if all(y % prime == 0 for y in v[m:]):
                        keep.append(prime)
                        marked.add(max(range(len(entries)), key=lambda j: val(entries[j], prime)))
                    else:
                        totals[1] += 1
                B = prod(val_ for i, val_ in enumerate(entries) if i and i not in marked)
                assert (G[-1]*G[m]) % (B*B) == 0
                totals[2] += 1
                for k in range(1, len(keep)+1):
                    E = sum(max(y-x-k+1, 0) for x, y in zip(R, R[1:]))
                    for ps in combinations(keep, k):
                        assert (E+3)*prod(ps) >= R[-1]-R[m]
                        totals[3] += 1
    return totals


def rounded_example():
    a, U = 8, Fraction(1)
    # Aritmética exacta para ceil(a² U/(U+sqrt(n))). Se halla el
    # menor entero b con (a²-b)² num(U)² <= b² n den(U)².
    from math import isqrt
    for n in range(1, 16):
        w2 = n if n & (n-1) == 0 else 1
        num, den = U.numerator, U.denominator
        A = num*num - w2*den*den
        if A == 0:
            b = (a*a+1)//2
        else:
            assert A > 0
            b = (a*a*num*num-isqrt(w2*(a*a*num*den)**2)+A-1)//A
        assert (a*a-b)**2*num**2 <= b*b*w2*den**2
        assert (a*a-b+1)**2*num**2 > (b-1)**2*w2*den**2
        next_U = U*a*a/b
        V = next_U-U
        assert V > 0 and V**2 <= w2 <= (V+9*U/(a*a))**2
        assert b >= 2*a and next_U >= Fraction(n+1,2)
        a, U = b, next_U
    return n


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Ejecutar sin -O")
    for title, total in zip(("Transiciones", "Pérdidas de primos o ausencias", "Divisibilidades B²", "Cotas de cruce"), finite_checks()):
        print(title, total)
    print("Pasos con redondeo exacto", rounded_example())
