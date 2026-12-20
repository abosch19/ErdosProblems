"""Verifica fragmentos finitos del argumento de erdos-243-cuadrados.md."""

from math import gcd, isqrt, prod


def jacobi(b, n):
    assert n > 0 and n % 2 == 1
    signo = 1
    b %= n
    while b:
        while b % 2 == 0:
            b //= 2
            if n % 8 in (3, 5):
                signo = -signo
        if b % 4 == n % 4 == 3:
            signo = -signo
        b, n = n % b, b
    return signo if n == 1 else 0


def cuadrado(b):
    return b >= 0 and isqrt(b)**2 == b


def fabricar(B):
    # Para B pequeño se buscan módulos por selección directa. La demostración
    # de la cota asintótica usa otro procedimiento, de carácter probabilístico.
    m = []
    usados = prod(range(1, B+1))
    candidato = 2*B+1
    for i in range(B):
        faltan = {x for x in range(-B**2, B**2+1) if not cuadrado(x)}
        w = 1
        while faltan:
            t = candidato
            candidato += 2
            if gcd(usados,t) != 1:
                continue
            detectados = {x for x in faltan if jacobi(x,t) == -1}
            if detectados:
                w *= t
                usados *= t
                faltan -= detectados
        m.append(w)
    M = prod(m)
    Z = sum(-i*(M//t)*pow(M//t, -1, t) for i,t in enumerate(m,1)) % M
    assert all((Z+i) % t == 0 for i,t in enumerate(m,1))
    return m, M, Z


def testar(B):
    m, M, Z = fabricar(B)
    for i,x in enumerate(m):
        assert gcd(M//x,x) == 1
        # Volver a probar con raíces cuadradas explícitas módulo cada primo.
        d, q = 3, x
        posibles = set(range(-B*B, B*B+1))
        while d*d <= q:
            if q % d == 0:
                restos = {a*a % d for a in range(d)}
                posibles = {v for v in posibles if v%d in restos}
                while q%d == 0:
                    q //= d
            d += 2
        if q > 1:
            restos = {a*a % q for a in range(q)}
            posibles = {v for v in posibles if v%q in restos}
        assert posibles == {a*a for a in range(B+1)}
    # Estado local de recorrido. Una subida que llega al bloque no puede
    # ir seguida de un descenso entre dos alturas del bloque.
    revisadas = 0
    for i in range(1,B+1):
        for u in range(1,B+1):
            for v in range(-B,B+1):
                if not v:
                    continue
                revisadas += 1
                if cuadrado(u*v):
                    assert v > 0
                    g = gcd(u,v)
                    assert cuadrado(u//g) and cuadrado(v//g)
    return M.bit_length(), revisadas


def probar_congruencia():
    casos = 0
    for c in range(1,41):
        for d in range(1,81):
            for a in range(d//c+1,d//c+7):
                y = a*c-d
                w = a*d
                for b in range(w//y+1,w//y+7):
                    z = b*y-w
                    assert (d*d-(y-c)*(z-y)) % y == 0
                    casos += 1
    return casos


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Ejecutar sin -O para activar las comprobaciones.')
    print('Congruencias comprobadas', probar_congruencia())
    for B in (4,8,12,16,24,32):
        bits, total = testar(B)
        print(f'B={B}, longitud de M en bits={bits}, pares verificados={total}')
