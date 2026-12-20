"""Controles de la nota de reciprocidad. La parte de estados solo usa residuos mod 24."""
from collections import deque
from math import gcd

def jacobi(a,m):
    r=1
    while m>1:
        a%=m
        if not a:
            return 0
        while a%2==0:
            a//=2
            if m%8 in (3,5):r=-r
        if a%4==m%4==3:r=-r
        a,m=m,a
    return r

def paso(p,r,u):
    if p%2:
        e=(p-1)//2*((u-r)//2)
    else:
        if (u-r)%4 or (p%4==0 and (u-r)%8):return 0
        e=(p//2)*((u-r)//4)
    return 1-2*(e%2)

def recorridos():
    total=0
    for p in range(1,201):
        cuadrados={j*j%(2*p) for j in range(1,2*p,2) if gcd(j,p)==1}
        for r in range(-95,100,2):
            for u in range(-99,100,2):
                if r*u%(2*p) not in cuadrados:continue
                assert paso(p,r,u)==jacobi(p,abs(r))*jacobi(p,abs(u))
                total+=1
    return total

def estados():
    # Comienza después de un salto de 3 con altura de clase 1.
    cola=deque((p,3,1) for p in range(1,24,3))
    vistos=set()
    total=0
    while cola:
        p,r,s=cola.popleft()
        if (p,r,s) in vistos:continue
        vistos.add((p,r,s))
        for t in (1,3,*range(-23,0,2)):
            q=(p+t)%24
            if q%3==0 or (t<0 and (r<0 or t%24 in (7,9))):continue
            u=s*paso(p,r,t)
            if not u:continue
            if t==1 and u!=1:continue
            if t==3:
                if u!=jacobi(p,3):continue
                assert p%3==1
            else:
                cola.append((q,t,u))
            total+=1
    return len(vistos), total

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Ejecutar sin -O.')
    print('Signos de reciprocidad',recorridos())
    print('Estados y transiciones',estados())
