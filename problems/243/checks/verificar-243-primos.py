"""Pruebas finitas independientes de las fórmulas de erdos-243-primos.md."""

from math import gcd


def exponente(x, primo):
    e = 0
    while x % primo == 0:
        x //= primo
        e += 1
    return e


def probar_reduccion():
    casos = descensos = 0
    for p in range(1, 81):
        for v in range(1, 501):
            if gcd(p, v) != 1:
                continue
            factores = [(r, exponente(v, r)) for r in range(2, v+1)
                        if v % r == 0 and all(r % t for t in range(2, int(r**0.5)+1))]
            for a in range(v//p + 1, v//p + 14):
                q = a*p - v
                k = gcd(q, a*v)
                nuevo_p, nuevo_v = q//k, a*v//k
                assert gcd(p, q) == gcd(nuevo_p, nuevo_v) == 1
                assert k == gcd(q, a*a)
                assert a*(p*nuevo_v-v*nuevo_p) == v*nuevo_v
                casos += 1
                for r, e in factores:
                    if exponente(nuevo_v, r) < e:
                        assert exponente(a, r) == e
                        assert k % r**(e+1) == 0
                        assert q >= r**(e+1)*nuevo_p
                        descensos += 1
    return casos, descensos


def probar_cruce():
    # Para un cruce desde Z-1 o Z-2, el paso anterior es -1, 1 o 3.
    # Enumeramos estados locales primitivos sin imponer la condición de cuadrado.
    revisados = 0
    for distancia in (1, 2):
        for previo in (-1, 1, 3):
            if distancia + previo <= 0:
                continue
            modulo = 3 if previo == 3 else (5 if distancia == 1 else 17)
            u1 = (36-distancia) % modulo if modulo != 3 else None
            for u in range(modulo):
                if u1 is not None and (u + previo) % modulo != u1:
                    continue
                for v in range(modulo):
                    if modulo == 3 and not v:
                        continue
                    for a in range(modulo):
                        u_sig = (u*a-v) % modulo
                        if u_sig != (u+previo) % modulo:
                            continue
                        v_sig = a*v % modulo
                        if modulo == 3 and not v_sig:
                            continue
                        for b in range(modulo):
                            revisados += 1
                            if modulo == 3 and b*v_sig % modulo == 0:
                                continue
                            assert (b*u_sig-v_sig) % modulo != (u_sig+3) % modulo
    return revisados


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Ejecutar sin -O para activar las comprobaciones.")
    estados, descensos = probar_reduccion()
    print(f"{estados} transiciones reducidas. {descensos} descensos de exponente.")
    print(f"{probar_cruce()} pruebas de cruce sin contraejemplos locales.")
