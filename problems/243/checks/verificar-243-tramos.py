"""Identidades exactas de la nota de tramos. No se simula el límite infinito."""
from fractions import Fraction as F
from math import gcd
from random import Random


def cross(u, v):
    return u[0]*v[1]-u[1]*v[0]


def bilinear(p, q):
    a, b, c, d, e = p
    f, g, h, k, l = q
    return a*l + e*f - b*k - d*g + 2*c*h


def four_blocks(rng):
    # Four freely chosen vectors, signed slopes and positive block sizes.
    X = [rng.randint(10**8, 10**9)]
    m, s, U = [], [], []
    P, V = [], []
    p, q, r = (F(rng.randint(-6, 6), rng.randint(1, 4)) for _ in range(3))
    for j in range(5):
        x = X[j]
        P.append((x, x*p, x*q, x*r, x*(p*r-q*q)))
        assert bilinear(P[j], P[j]) == 0
        if j == 4:
            break
        m.append(rng.randint(-500, 500))
        s.append(rng.randint(1, 12000))
        X.append(x + s[j]*m[j])
        y = X[j+1]
        assert y > 0
        u, v = 0, 0
        while not (u or v) or (U and not cross((u, v), U[-1])):
            u, v = rng.randint(-12000, 12000), rng.randint(-12000, 12000)
        U.append((u, v))
        t = F(s[j], x*y)
        p, q, r = p+t*u*u, q+t*u*v, r+t*v*v
    for j in range(4):
        V.append(tuple(F(y-x, s[j]) for x, y in zip(P[j], P[j+1])))
        assert bilinear(V[j], V[j]) == bilinear(V[j], P[j]) == 0

    def pairing(i, j):
        return -bilinear(V[i], V[j])

    b, c, d = (F(cross(U[j], U[j+1]), X[j+1]) for j in range(3))
    for j, v in enumerate([b, c, d]):
        assert pairing(j, j+1) == v*v
    L, M = cross(U[0], U[2]), cross(U[1], U[3])
    t, u, w = pairing(0, 2), pairing(1, 3), pairing(0, 3)
    assert t*X[1]*X[2] == L**2-s[1]*c*c*m[0]*X[2]+s[1]*b*b*m[2]*X[1]
    assert u*X[2]*X[3] == M**2-s[2]*d*d*m[1]*X[3]+s[2]*c*c*m[3]*X[2]
    assert L*M == b*d*X[1]*X[3]+c*X[2]*cross(U[0], U[3])
    eta = (s[2]*d*L+s[1]*b*M)/X[2]
    assert eta**2 == ((s[2]*d)**2*t + (s[1]*b)**2*u
                      + s[1]*s[2]*(t*u+b*b*d*d-c*c*w))


def interval(rng):
    # An arbitrary quadratic residue at the first step, followed by u = k h.
    g = rng.randint(1, 32)
    C, D = [g*rng.randint(2, 20)], [g*rng.randint(3, 60)]
    e = rng.randint(2, 9)
    a, h = [], []
    for _ in range(e+1):
        a.append(D[-1]//C[-1]+rng.randint(1, 3))
        C.append(a[-1]*C[-1]-D[-1])
        D.append(a[-1]*D[-1])
        h.append(C[-1]-C[-2])
    k = rng.randint(-100, 100)
    u = [k*t for t in h]
    u[0] += C[1]//gcd(C[1], a[0]**2)
    assert all((u[i+1]-a[i]**2*u[i]) % C[i+1] == 0 for i in range(e))
    H = [0, u[0]]
    for i in range(e):
        v = (u[i+1]-a[i]**2*u[i])//C[i+1]
        H.append((a[i+1]+a[i])*H[-1]-a[i]**2*H[-2]+C[0]*v)
        assert C[i+1]*H[-1] == C[i+2]*H[-2]+C[0]*u[i+1]
    assert C[1]*(H[e+1]-H[e]-u[e]) == u[0]*h[e]-u[e]*h[0]
    for i in range(e):
        x = rng.randint(1, 20)
        z = x*a[i]*h[i]-rng.randint(-10, 10)*C[i+1]
        num = x*x*h[i]*h[i+1]-z*z
        assert num % (C[i+1]*gcd(C[i], D[i])) == 0
    return e


if __name__ == "__main__":
    rng = Random(243)
    count = 0
    for _ in range(1200):
        four_blocks(rng)
        count += interval(rng)
    print(f"1200 identidades de cuatro tramos, 1200 extremos y {count} discriminantes.")
