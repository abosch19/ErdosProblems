"""Comprobaciones finitas de las dos notas sobre el problema 243.

Ejecutar con python3 verificar-243.py. No prueba las estimaciones asintóticas.
"""

from math import isqrt


def primos(limite):
    for p in range(3, limite, 2):
        if all(p % i for i in range(2, isqrt(p) + 1)):
            yield p


def formas(u, v):
    return u*v, v*(5*v+4*u), -v*(3*v+4*u), -(5*v+4*u)*(3*v+4*u)


def comprobar_caracteres():
    total = 0
    for p in primos(300):
        if p <= 40:
            continue
        cuadrados = {x*x % p for x in range(p)}
        chi = [0 if x == 0 else (1 if x in cuadrados else -1) for x in range(p)]
        for x in range(-4, 5):
            for y in range(-4, 5):
                if x == y:
                    continue
                sumas = [0] * 4
                for h in range(p):
                    for i, f in enumerate(formas(h+x, h+y)):
                        sumas[i] += chi[f % p]
                if any(abs(s) != 1 for s in sumas):
                    raise AssertionError((p, x, y, sumas))
                total += 4
    return total


def comprobar_arbol():
    # Normalización válida para p que no divide a v. Se divide por v.
    casos = descartes = 0
    for p in primos(150):
        cuadrados = {x*x % p for x in range(p)}
        for u in range(1, p):
            for t in range(2, 13):
                positivo = (t-1)*(t+3) + 4*u
                negativo = -(t-1)*(3*(t-1)+4*u)
                for i in range(1, t):
                    s = i+1 if i < t-1 else i+u
                    previsto = -i*(3*i+4) if i < t-1 else negativo
                    if i*i-4*i*s != previsto or (i == t-1 and i*i+4*s != positivo):
                        raise AssertionError((p, u, t, i))
                if t == 2 and (positivo, negativo) != formas(u, 1)[1:3]:
                    raise AssertionError((p, u, t))
                casos += 1
                discriminantes = [positivo, negativo] + [-i*(3*i+4) for i in range(1, t-1)]
                if any(d % p in cuadrados for d in discriminantes):
                    continue
                padres = {1}
                for i in range(1, t+1):
                    s = i if i < t else i-1+u
                    objetivos = {s*y % p for y in padres}
                    padres = {x for x in range(p) if x*(x+i-1) % p in objetivos}
                if padres:
                    raise AssertionError((p, u, t, padres))
                descartes += 1
    return casos, descartes


if __name__ == "__main__":
    casos, descartes = comprobar_arbol()
    print(f"{casos} casos de discriminantes y {descartes} obstrucciones modulares.")
    print(f"{comprobar_caracteres()} sumas completas de caracteres.")
