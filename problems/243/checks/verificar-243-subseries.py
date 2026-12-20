"""Comprobaciones finitas de la nota sobre subseries. No prueban la trascendencia."""
from fractions import Fraction as F
from random import Random
from itertools import product
from math import comb
from math import gcd


def rank(M):
    A=[list(map(F,row)) for row in M]
    if not A:
        return 0
    i=0
    for j in range(len(A[0])):
        k=next((k for k in range(i,len(A)) if A[k][j]),None)
        if k is None:
            continue
        A[i],A[k]=A[k],A[i]
        p=A[i][j]
        A[i]=[x/p for x in A[i]]
        for k in range(i+1,len(A)):
            v=A[k][j]
            A[k]=[x-v*y for x,y in zip(A[k],A[i])]
        i+=1
    return i


def checks():
    rng=Random(243)
    steps=0
    dims=0
    for _ in range(600):
        n=rng.randrange(2,10)
        a=[rng.randrange(2,11)]
        for j in range(n-1):
            a.append(a[-1]**2-a[-1]+1+rng.randrange(0,4))
        x=[F(rng.randrange(1,10),rng.randrange(10,30)*a[-1]**2)]
        for c in reversed(a):
            x.append(x[-1]+F(1,c))
        x.reverse()
        b=[F(rng.randrange(-9,10),rng.randrange(1,8)) for j in range(n)]
        assert sum(bi/ai for bi,ai in zip(b,a))==b[0]*x[0]+sum((b[j]-b[j-1])*x[j] for j in range(1,n))-b[-1]*x[-1]
        for j,ai in enumerate(a):
            t=1/x[j]
            d=ai-t
            assert t+t*t/d==1/x[j+1]
            assert x[j+1]==d*x[j]**2/(1+d*x[j])
            steps+=1
        for s in range(1,5):
            V=[tuple(rng.randrange(-4,5) for i in range(s)) for j in range(n)]
            A=[tuple(x-y for x,y in zip(v,V[0])) for v in V]
            B=[tuple(x-y for x,y in zip(v,u)) for u,v in zip(V,V[1:]+V[:1])]
            assert rank(A)==rank(B)
            dims+=1
    h=0
    for s in range(1,10):
        W=list(product((0,1),repeat=s))
        assert rank(W)==s
        E=[tuple(int(i==j) for i in range(s)) for j in range(s)]
        assert rank([tuple(x-y for x,y in zip(v,E[0])) for v in E])==s-1
        for C in (1,5,20,100):
            for g in range(1,20):
                d=(C+1)*g*s+1
                L=(C+1)*d
                assert (d+1)*comb(d+s,s)>L*(comb(d+s,s)-comb(d-g+s,s))
                h+=1
    print(steps,"transformaciones,",dims,"espacios de diferencias,",h,"cotas de codimensión")

if __name__=="__main__":
    checks()
