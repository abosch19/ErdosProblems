"""Verifica identidades finitas de erdos-243-inversion.md, no sustituye la demostración."""
from fractions import Fraction as F
from random import Random
from math import isqrt, log
from itertools import product


def inversas(h):
    paths = [(h[-1],)]
    s = 0
    for v in reversed(h[:-1]):
        t = s + v
        others = []
        for path in paths:
            disc = s*s + 4*t*path[-1]
            if disc < 0:
                continue
            r = isqrt(disc)
            if r*r != disc:
                continue
            for y in {(-s+r)//2,(-s-r)//2}:
                assert y*(y+s)==t*path[-1] and y!=0
                others.append(path + (y,))
        paths=others
        s=t
        if not paths:
            break
    return paths


def signos(h):
    H=max(h)
    n=0
    for path in inversas(h):
        s=0
        b=F()
        neg=False
        for i in range(1,len(path)):
            y=path[i]
            t=s+h[-i-1]
            if y>0:
                assert not neg and 1<=y<=H
                b+=F(y,path[i-1])
                assert b==F(t,y)
                assert i-log(H)<=b<=i+6*H**0.5+2*log(t)
            elif neg:
                assert F(s,-path[i-1])>=1+F(t,-y)
            else:
                assert len(path)-1-i<2*H**0.5
                neg=True
            s=t
            n+=1
    return n


def diferencias(N):
    rng=Random(243)
    for _ in range(N):
        s,u,h,y,v,m=[rng.randint(1,10000) for _ in range(6)]
        M=F(y*(y-h),s)
        M2=F(v*(v-h),s+u)
        assert M2-M==((y+v-h)*(v-y)-u*M)/(s+u)
        a=lambda V:F((y+V)*(y+V-h),m)
        b=lambda V:h+F((y+V+m)*(y+V-m-h),m)
        assert b(0)-a(0)==b(11)-a(11)==-m
    return N


def rectangulos(B):
    checks=0
    for h in product(range(1,B+1),repeat=5):
        rows=[inversas(h[:j]) for j in (3,4,5)]
        for col in product(*rows):
            Y=[c[::-1][:3] for c in col]
            if min(min(y) for y in Y)<=0:
                continue
            if all(len({y[k+1]-y[k] for y in Y})==1 for k in (0,1)):
                assert h[0]==h[1]
                checks+=1
    return checks


if __name__=="__main__":
    n=sum(signos(h) for h in product(range(1,15),repeat=4))
    n+=sum(signos((r,)*100) for r in range(1,41))
    print(n, 'pasos de inversión', diferencias(25000), 'pares de identidades', rectangulos(9), 'rectángulos')
