"""Comprobaciones finitas de la nota sobre el exponente 3/2.
No comprueba los resultados de aproximación ni de distribución de primos.
"""
from fractions import Fraction as Q
from math import gcd,isqrt
from itertools import product


def validar_ganancias():
    assert sum((Q(1,2**t) for t in range(2,30)),Q()) == Q(1,2)-Q(1,2**29)
    assert Q(1,8)+Q(1,8)*Q(1,4) == Q(5,32)
    assert Q(1,2)-Q(1,32)+Q(5,32)-Q(1,8)==Q(1,2)
    tabla=[(Q(2,3),Q(1)),(Q(1,3),Q(3,4)),(Q(11,12),Q(11,8)),(Q(1,6),Q(5,8)),(Q(1,6),Q(3,8)),(Q(1,2),Q(3,4)),(Q(1,6),Q(1,4)),(Q(1,2),Q(3,4))]
    assert min(g/c for c,g in tabla)==Q(3,2)
    for k in range(1,40):
        s=Q(1,2**k) if k<4 else Q()
        tau=(1-s)/k
        assert tau+max(Q(),Q(2,3)-s)<=Q(11,12)
        assert tau+max(Q(),Q(1,6)-s/2)<=Q(1,2)
    return len(tabla)


def validar_normas():
    casos=0
    for a,b in product(range(1,35),repeat=2):
        x=Q(a*a,b*b)
        assert 1-(2+x)+2*(2+x)**2==2*x*x+7*x+7
        if gcd(a,b)==1:
            y=4*a*a+21*b*b
            assert y%35 or isqrt(y//35)**2!=y//35
        casos+=1
    return casos


def validar_tercer_nivel():
    negativos=positivos=0
    for p in (5,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139):
        sq={t*t%p for t in range(p)}
        z=[r for r in range(p) if (r*r+r+2)%p==0]
        for x in range(1,p):
            if (12+4*x)%p in sq or (-12-8*x)%p in sq:continue
            if any((1+(2+x)*r)%p in sq for r in z):continue
            if z:
                assert len(z)==2
                positivos+=1
            else:
                negativos+=1
            # invertir tres veces con saltos previos 1,1,x y salto actual 1
            objetivo={1}
            for prev,suma in [(0,1),(1,2),(2,2+x)]:
                der={suma*j%p for j in objetivo}
                objetivo={i for i in range(p) if i*(i+prev)%p in der}
            assert not objetivo
    return negativos,positivos


def validar_dependencias():
    # Todas las combinaciones de tres fallos dan al menos tres factores
    # distintos en algún producto, incluso cuando hay colisiones de ceros.
    from itertools import combinations
    casos=0
    for tri in combinations(range(2,26),3):
        for exps in product([0,1],repeat=3):
            sets=[{(i-1)*(i+3)} ^ ({3*(i-1)} if e else set()) for i,e in zip(tri,exps)]
            V=[set()]
            for S in sets:
                V += [x^S for x in V]
            assert max(map(len,V))>=3
            casos+=1
    return casos


if __name__=="__main__":
    print("Filas del balance",validar_ganancias())
    print("Normas",validar_normas())
    print("Prohibiciones de tercer nivel, -7 no residuo y residuo",validar_tercer_nivel())
    print("Dependencias probadas",validar_dependencias())
