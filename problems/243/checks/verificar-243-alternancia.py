"""Verificación de tramos alternados. Solo utiliza la biblioteca estándar."""

from fractions import Fraction
from math import gcd, prod


def modulos(p, q, pasos):
    return [p if i % 2 == 0 else q for i in range(pasos+1)]


def raiz_menos_uno(r, modulo, potencia):
    if potencia == 0:
        return 0
    assert (r*r+1) % modulo == 0 and modulo % 2 == 1
    e = 1
    while e < potencia:
        e = min(2*e, potencia)
        m = modulo**e
        r = (r - (r*r+1)*pow(2*r, -1, m)) % m
    return r


def construir(b, pasos, invertir):
    p, q = b*b+(b+1)**2, (b+2)**2+(b-1)**2
    assert q == p+4 and b % 3 == 0 and b >= 3
    c = modulos(q, p, pasos) if invertir else modulos(p, q, pasos)
    a, d = c[1:-1].count(p), c[1:-1].count(q)
    u, v = p**a, q**d
    x = raiz_menos_uno(b*pow(b+1, -1, p) % p, p, a)
    y = raiz_menos_uno((b+2)*pow(b-1, -1, q) % q, q, d)
    r = x + u*((y-x)*pow(u, -1, v) % v)
    assert (r*r+1) % (u*v) == 0
    # Calcular a_L módulo el último valor sin construir el entero enorme.
    def ultimo(z):
        m = u*v*c[-1]
        z %= m
        for i in range(pasos-1):
            t, resto = divmod(c[i]*(z*z+1), c[i+1])
            assert resto == 0
            m //= c[i+1]
            z = (t-z) % m
        return z

    base = ultimo(r)
    dif = ultimo(r+u*v)-base
    t = (-base*pow(dif, -1, c[-1])) % c[-1]
    a1 = r+t*u*v
    if a1 < 5:
        a1 += u*v*c[-1]
    return a1, c


def verificar(a1, c, exacta):
    # Se usa el redondeo sobre D y C. No se usa la fórmula de a_{i+1}.
    d = c[0]*a1-c[1]
    assert gcd(c[0], d) == 1
    x = Fraction(c[0], d)
    previo = 0
    m = prod(c)
    for j, k in enumerate(c[:-1]):
        if not exacta:
            d %= m
        a = (2*d+k)//(2*k)+1
        assert a*k-d == c[j+1]
        if exacta:
            assert a > previo
            previo = a
            assert x == Fraction(k, d)
            x -= Fraction(1, a)
        m //= k
        d *= a
    assert d % c[-1] == 0
    if exacta:
        assert x == Fraction(1, d//c[-1])
        assert d//c[-1]+1 > previo


def contar(p, q, pasos):
    c = modulos(p, q, pasos)
    m = prod(c[1:])
    exitos = finales = 0
    for a1 in range(5, 5+m):
        d, periodo = a1*p-q, m
        for i in range(1, pasos):
            d = d*a1 % periodo
            a1, resto = divmod(d+c[i+1], c[i])
            if resto:
                break
            periodo //= c[i]
        else:
            exitos += 1
            finales += d*a1 % c[-1] == 0
    esperado = prod(sum((a*a+1) % k == 0 for a in range(k)) for k in c[1:-1])
    assert exitos == esperado*c[-1]
    assert finales == esperado*sum(a*a % c[-1] == 0 for a in range(c[-1]))
    return m


def paridad():
    casos = 0
    for p in range(1, 101):
        for q in range(2, 101, 2):
            if gcd(p, q) != 1:
                continue
            for z in range(2*q):
                if (z*z+1) % q:
                    continue
                a = p*((z*z+1)//q)-z
                assert a % 2 == 0
                casos += 1
    return casos


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Ejecutar sin -O para activar las comprobaciones.')
    print('Casos de la obstrucción de paridad', paridad())
    print('Representantes enumerados', sum(contar(p, q, L) for p,q,L in
          [(5, 13, 5), (13, 5, 5), (25, 29, 3), (29, 25, 3), (25, 29, 4)]))
    n = 0
    for b in (3, 6, 9, 12, 39, 111, 999):
        for orientacion in (False, True):
            for longitud in (*range(1, 13), 25, 100, 301):
                verificar(*construir(b, longitud, orientacion), longitud <= 12)
                n += 1
    print('Tramos comprobados', n)
    print('Ejemplo con numeradores 25 y 29, 10 saltos, a_1 =', construir(3,10,False)[0])
