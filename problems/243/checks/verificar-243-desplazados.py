"""Verifica identidades finitas de las notas sobre desplazamientos y factores.
Los límites, y la cota externa para ecuaciones hiperelípticas, no se verifican aquí.
"""
from fractions import Fraction as Q
from math import gcd, prod
from random import Random


def revisar_residuos():
    casos = cancelaciones = fijos = 0

    def visitar(p, g, altura, ps, qs, cs, ks, profundidad):
        nonlocal casos, cancelaciones, fijos
        for t in range(-4, 5):
            q = p + t
            if abs(4*t) >= p or gcd(p, q) != 1:
                continue
            h = g*t
            siguientes = [1] if profundidad == 0 else [k for k in range(1, 10) if q % k == 0 and q//k >= 5]
            for k in siguientes:
                if profundidad:
                    visitar(q//k, g*k, altura + [h], ps+[p], qs+[q], cs+[p*g], ks+[k], profundidad-1)
                    continue
                P, R, H = ps+[p], qs+[q], altura+[h]
                x, z = Q(1), Q(H[0])
                for l, K in enumerate(ks):
                    y = x*x*Q(P[l], R[l])-x+Q(R[l+1], P[l+1])
                    w = z*(R[l]-z)/(K*P[l])
                    assert w == R[l+1]-P[l+1]*y
                    assert w.denominator % (z.denominator**2) == 0
                    assert (y.denominator == 1) == (y == 1) == (min(H[:l+2]) == max(H[:l+2]))
                    x, z = y, w
                    casos += 1
                    cancelaciones += K > 1
                    fijos += y == 1

    for p in (13, 17, 22, 31, 40, 59, 101):
        visitar(p, 1, [], [], [], [], [], 3)
    return casos, cancelaciones, fijos


def revisar_ordenes():
    rng = Random(243)
    pares = valores_criticos = 0
    for _ in range(500):
        p = rng.randrange(100, 100000)
        c = [p]
        for j in range(5):
            c.append(c[-1]+rng.randint(-c[-1]//200, c[-1]//200))
        d = [Q(b, a) for a, b in zip(c,c[1:])]

        def f(i, x):
            return x*x/d[i]-x+d[i+1]

        b = [f(i,d[i]/2) for i in range(4)]
        for i in range(4):
            assert b[i] == d[i+1]-d[i]/4
            x = Q(rng.randrange(2, 100))
            assert f(i, x)-b[i] == (x-d[i]/2)**2/d[i]
            assert f(i,Q(1)) == 1+Q(c[i+2]-2*c[i+1]+c[i], c[i+1])
            valores_criticos += 1
            if i>=1:
                assert 0 < b[i] < f(i, b[i-1]) < 1
            if i>=2:
                assert f(i,b[i-1]) < f(i,f(i-1,b[i-2])) < 1
        for m in (0,1):
            X = Q(m)
            A, T = m, 1
            for i in range(4):
                X = f(i,X)
                A,T = c[i]*A*A-c[i+1]*A*T+c[i+2]*T*T, c[i+1]*T*T
                assert X == Q(A,T)
                pares += 1
    return pares, valores_criticos


def revisar_estados():
    pares = enteros = resoluciones = 0
    for c1 in range(1, 50):
        for v1 in range(3*c1, 21*c1):
            v, c, a = v1, c1, []
            C = [c]
            for _ in range(7):
                m = (2*v+c)//(2*c)+1
                u = m*c-v
                if 4*abs(u-c) >= c:
                    break
                a.append(m)
                v,c = m*v,u
                C.append(c)
            h = [y-x for x,y in zip(C,C[1:])]
            for j in range(1,len(a)):
                if h[j] == h[j-1]:
                    resoluciones += 1
                    assert C[j]*(a[j]-1) == (a[j-1]-1)*(C[j-1]*a[j-1]-h[j])
                    assert gcd(a[j]-1,a[j-1]-1)*C[j] >= a[j-1]-1
                    s = j
                    while s and h[s-1] == h[j]:
                        s -= 1
                    W = C[j-1]*a[j-1]-h[j-1]
                    for i in range(s,j):
                        assert gcd(a[i]-1,W) <= abs(C[j-1]-h[j-1])*prod(C[i+1:j])
                for i in range(j):
                    for m in (0,1):
                        A,T=m,1
                        for r in range(i,j):
                            A,T=C[r]*A*A-C[r+1]*A*T+C[r+2]*T*T,C[r+1]*T*T
                        for u in (0,1):
                            assert (A-u*T)%gcd(a[i]-m,a[j]-u)==0
                            pares += 1
                        if m==1:
                            assert (A%T==0)==(A==T)==(max(h[i:j+1])==min(h[i:j+1]))
                            enteros += A%T==0
    return pares, enteros, resoluciones


if __name__ == '__main__':
    print("Pasos, cancelaciones e imágenes iguales a 1", revisar_residuos())
    print("Composiciones y valores críticos", revisar_ordenes())
    print("Divisibilidades, imágenes enteras de 1 y pasos constantes", revisar_estados())
