"""Identidades exactas de la prueba de separación. No verifica la cota externa."""
from fractions import Fraction as F
from itertools import product
from math import gcd


def step(x, d):
    return x+x*x/d


def quartics():
    count = 0
    for A, c, e, f in product(range(1, 8), repeat=4):
        # The second critical ratio may be negative.
        r = F(4*c*e*f-e**3, 4*c*c*f)
        U, V = r.numerator, r.denominator
        assert F(f, e)-r == F((2*c*f-e*e)**2, 4*c*c*e*f)

        def form(Z):
            return 4*V*Z*(Z+f)+U*e*f

        assert form(F(-e*e, 4*c)) == 0
        for Y in range(2, 8):
            J = Y*(A*Y-c)
            Z = F(J*(J+e), c)
            P = (2*J+e)**2+4*c*f-2*e*e
            assert 4*c*c*form(Z) == V*(2*J+e)**2*P
            if 2*c*f > e*e:
                assert P > 0
            count += 1
    print(f"Identidades de las dos cuárticas: {count}")


def affine():
    count = 0
    for a, b, p, q in product(range(1, 9), repeat=4):
        x, y = F(5*a+2, a), F(11*b+3, b)
        d, e = F(p, a), F(q, b)
        s = (2*y+e)/(2*x+d)
        u = y-s*x
        S = s*s*d/e
        U = step(u, e)
        assert 2*u+e == s*d and 4*U+e == S*d
        assert step(y, e) == S*step(x, d)+U
        assert -U/S == step(-u/s, d)
        # Scaled increments with no cancellation at these two positions.
        Z, W = b*u, -a*u/s
        Zn, Wn = q*U, -p*U/S
        assert Z*(Z+q) == b*Zn and W*(W+p) == a*Wn
        assert Zn.denominator % Z.denominator**2 == 0
        assert Wn.denominator % W.denominator**2 == 0
        count += 1
    print(f"Relaciones en los dos sentidos: {count}")


def denominators():
    checked = 0
    for seed, v, p, q, k in product(range(-7, 8), range(1, 8), range(1, 6),
                                    range(1, 8), range(1, 4)):
        z = F(seed, v)
        initial = z.denominator
        for _ in range(4):
            w = z*(z+q)/(p*k)
            assert w.denominator % z.denominator**2 == 0
            z = w
        assert z.denominator % initial**16 == 0
        checked += 1
    print(f"Trayectorias de denominadores con cuatro pasos: {checked}")


def tails():
    checked = 0
    for C, D in product(range(1, 13), range(30, 55)):
        for i in range(6):
            a = D//C+1+(i % 2)
            c, d = a*C-D, a*D
            assert c > 0
            g, G = gcd(C, D), gcd(c, d)
            assert G % g == 0
            q, v, k = c//g, D//g, G//g
            assert k % gcd(v, q) == 0
            y, z = F(C, D), F(-1, a)
            t = y+z
            r = -1/y-1/z
            assert t == F(c, d) and r == F(c, C)
            assert r*(4/t+r) == (1/y-1/z)**2
            assert max(abs(r.numerator), r.denominator) <= (
                abs(y.numerator*z.numerator)*max(1, t/abs(y*z)))
            C, D = c, d
            checked += 1
    print(f"Descomposiciones de colas y factores de cancelación: {checked}")


quartics()
affine()
denominators()
tails()
