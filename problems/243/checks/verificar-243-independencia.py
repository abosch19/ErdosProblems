"""Controles finitos de las identidades de erdos-243-independencia.md.

La independencia algebraica se argumenta en la nota, no mediante estos controles.
Solo se usa la biblioteca estándar.
"""
from fractions import Fraction as F
from math import comb, gcd

def comprobar_dinamica():
    total = 0
    for p in range(1, 25):
        for v in range(2*p, 40*p, 3):
            if gcd(p, v) != 1:
                continue
            for i in range(6):
                a = (2*v+p)//(2*p)+1
                pn = a*p-v
                vn = a*v
                an = (2*vn+pn)//(2*pn)+1
                p2 = an*pn-vn
                d, dn = F(pn,p), F(p2,pn)
                assert a*a/d-a+dn == an
                assert d == F(a*a*pn, vn+a*pn)
                assert F(p,v) == F(1,a)+F(pn,vn)
                if d == 1:
                    assert 2*F(1,a-1)-2*F(1,a)-F(1,a*a) == F(p,v)**2-F(pn,vn)**2
                p, v = pn, vn
                total += 1
    return total

def comprobar_ordenes():
    # Coeficiente de T^(1-m) en P(1/T+1/(d-T))-P(1/T)-P(1/(d-T)).
    total = 0
    for num in range(1, 30):
        for den in range(1, 20):
            d = F(num,den)
            for m in range(2, 13):
                coef = [0]+[(-1)**i*(i+7) for i in range(1,m+1)]
                # (1/T+1/(d-T))^j=T^(-j)*(1-T/d)^(-j)
                c = sum(coef[j]*comb(2*j-m, j+1-m)/d**(j+1-m)
                        for j in [m-1,m])-coef[m-1]
                assert c == m*coef[m]/d and c != 0
                total += 1
    return total

def comprobar_dimension():
    total = 0
    for r in range(21):
        for C in range(1, 40):
            for g in range(1, 11):
                d = 2*(C+1)*(r+1)*g
                L = (C+1)*d
                codim = L*(comb(d+r,r)-comb(d-g+r,r))
                assert (d+1)*comb(d+r,r) > codim
                total += 1
    return total

def sumar(x,y):
    return [a+b for a,b in zip(x,y)]

def multiplicar(x,y):
    z = [F(0)]*len(x)
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y[:len(x)-i]):
                if b:
                    z[i+j] += a*b
    return z

def escalar(k,x):
    return [k*a for a in x]

def invertir(x):
    y = [F(1,x[0])]
    for k in range(1,len(x)):
        y.append(-y[0]*sum(x[i]*y[k-i] for i in range(1,k+1)))
    return y

def comprobar_series(ds):
    L = 65
    z = [F(0),F(1)]+[F(0)]*(L-2)
    uno = [F(1)]+[F(0)]*(L-1)
    x = multiplicar(z,invertir(sumar(uno,escalar(-ds[0],z))))
    s = t = u = [F(0)]*L
    for d,dn in zip(ds,ds[1:]):
        s = sumar(s,z)
        t = sumar(t,multiplicar(z,z))
        u = sumar(u,multiplicar(z,invertir(sumar(uno,escalar(-1,z)))))
        z2 = multiplicar(z,z)
        den = sumar(sumar(uno,escalar(-d,z)),escalar(d*dn,z2))
        z = multiplicar(escalar(d,z2),invertir(den))
    assert not any(z)
    assert s == x
    # Corolario para Sylvester, y detección directa de la primera desviación.
    defecto = sumar(sumar(escalar(2,u),escalar(-2,s)),escalar(-1,sumar(t,multiplicar(x,x))))
    if all(d == 1 for d in ds):
        assert not any(defecto)
    else:
        assert defecto[2] == 0
        assert defecto[3] == 2*(1-ds[0])
    return L

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Ejecutar sin -O.')
    print('Pasos racionales', comprobar_dinamica())
    print('Coeficientes de Laurent', comprobar_ordenes())
    print('Recuentos de dimensión', comprobar_dimension())
    print('Coeficientes de las series', sum(comprobar_series(ds) for ds in [
        [F(1)]*9, [F(102+i,101+i) for i in range(9)],
        [F(100+i,101+i) for i in range(9)], [F(25,29),F(29,25)]*5]))
