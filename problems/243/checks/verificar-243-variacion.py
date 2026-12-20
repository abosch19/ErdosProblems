"""Pruebas finitas de la nota sobre variación, independientes de Faltings."""
from fractions import Fraction as Q
from itertools import product
from math import gcd


def clase(z):
    if z==0:
        raise ValueError("No hay clase para cero")
    s=1 if z>0 else -1
    z=abs(z)
    p=2
    while p*p<=z:
        while z%(p*p)==0:
            z//=p*p
        p+=1
    return s*z


def primera_prueba(a,b,limite):
    """Comprueba (10) por la base de clases cuadráticas, con x=a²/b²."""
    grupo={1}
    for t in range(2,limite+1):
        A=clase((t-1)*(t+3)*b*b+4*a*a)
        B=clase(-(t-1)*(3*(t-1)*b*b+4*a*a))
        if A not in grupo and A*B//gcd(A,B)**2 not in grupo:
            return t
        N=clase(-(t-1)*(3*(t-1)+4))
        grupo=grupo|{z*N//gcd(z,N)**2 for z in grupo}
    return None


def clases():
    hallados={}
    for b in range(1,151):
        for a in range(1,151):
            if a==b or gcd(a,b)>1:
                continue
            t=primera_prueba(a,b,12)
            assert t is not None
            hallados[t]=hallados.get(t,0)+1
    return hallados


def caminos(h,p):
    x={h[-1]%p}
    S=0
    for v in reversed(h[:-1]):
        t=(S+v)%p
        derecho={t*r%p for r in x}
        x={r for r in range(p) if r*(r+S)%p in derecho}
        if not x:return False
        S=t
    return True


def pruebas_modulares():
    trios=repeticiones=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79):
        cuadrados={j*j%p for j in range(p)}
        for a,b,c in product(range(1,9),repeat=3):
            numeros=[b**4+signo*4*b*c*(a*a+b*b) for signo in (1,-1)]
            if all(j%p not in cuadrados for j in numeros):
                assert not caminos([a*a,b*b,c*c],p)
                trios+=1
        for t in range(2,11):
            for u,v in product(range(1,30),repeat=2):
                if v%p==0:continue
                x=u*pow(v,-1,p)
                nums=[-i*(3*i+4) for i in range(1,t-1)]
                nums.extend([(t-1)*(t+3)+4*x,-(t-1)*(3*(t-1)+4*x)])
                if all(j%p not in cuadrados for j in nums):
                    assert not caminos([u]+[v]*t,p)
                    repeticiones+=1
    return trios,repeticiones


def expansion():
    identidades=0
    for u,v in product(range(-50,51),repeat=2):
        z=Q(10*u*u+20*u*v-8*v*v,27)
        assert 4*u*u*v-Q(8,3)*(u+v)*z==Q(4,81)*(4*v-5*u)*(4*v*v-u*v+4*u*u)
        identidades+=1
    return identidades


if __name__=="__main__":
    print("Primer t por razón ensayada",clases())
    print("Ternas y repeticiones rechazadas",pruebas_modulares())
    print("Identidades cúbicas",expansion())
