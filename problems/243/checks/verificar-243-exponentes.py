"""Determinantes y aproximantes de erdos-243-exponentes.md, con fracciones exactas."""
from fractions import Fraction as F
from math import comb

def coeficientes(ds, ws, m):
    # Coeficientes de sum_j (w_0 ... w_{j-1})/t_j en las potencias t^{-1},...,t^{-m}.
    if m == 1:
        return [F(1)]
    a = coeficientes(ds[1:],ws[1:],m//2)
    d, w = ds[0],ws[0]
    return [F(1)]+[
        w*sum((-1)**i*d**(i-j)*comb(i-j-1,j-1)*a[j-1] for j in range(1,i//2+1))
        for i in range(2,m+1)]

def eliminar(a):
    # Eliminación simétrica sin pivoteo. La última columna auxiliar es la evaluación en 0.
    m = (len(a)+1)//2
    h = [a[i:i+m] + [F(i==0)] for i in range(m)]
    det, u = F(1), F(0)
    out = [(F(1), F(1), F(0))]
    for j in range(m):
        pivot = h[j][j]
        assert pivot != 0
        det *= pivot
        u += h[j][-1]**2/pivot
        for i in range(j+1,m):
            t = h[i][j]/pivot
            for k in range(j+1,m+1):
                h[i][k] -= t*h[j][k]
        if j+1 < m:
            out.append((det,h[j+1][-1],u))
    return out

def verificar_constantes():
    n=48
    total=0
    for w in map(F, [1,2,-2,3,-4,'1/2','-1/2','3/5','-3/7']):
        valores = eliminar(coeficientes([F(1)]*10,[w]*10,2*n+1))
        for j in range(1,n+1):
            k=j//2
            D,v,u=valores[k]
            Dj,vj,uj=valores[j]
            twos = (j&-j).bit_length()-1
            assert uj*sum(w**i for i in range(twos+1))==1
            if j%2==0:
                assert Dj==(-1)**k*w**(2*k)*D**2*(1+u/w)
                assert vj==w*v/(w+u)
            else:
                assert Dj==(-1)**k*w**(2*k)*D**2*v**2
                assert vj*v==-w*valores[k+1][0]/D
            total+=1
    return total

def verificar_pade(n):
    ds=[F(102+j,101+j) for j in range(12)]
    ws=[F(205+2*j,203+2*j) for j in range(12)]
    a=coeficientes(ds,ws,2*n+1)
    valores=eliminar(a)
    for k in range(1,n):
        filas=[a[i:i+k]+[-a[i+k]] for i in range(k)]
        for j in range(k):
            filas[j]=[x/filas[j][j] for x in filas[j]]
            for i in range(k):
                if i!=j:
                    filas[i]=[x-filas[i][j]*y for x,y in zip(filas[i],filas[j])]
        Q=[r[-1] for r in filas]+[F(1)]
        for i in range(k+1):
            c=sum(x*y for x,y in zip(Q,a[i:i+k+1]))
            assert c==(0 if i<k else valores[k+1][0]/valores[k][0])
    return n-1

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Ejecutar sin -O.')
    print('Matrices de Hankel', verificar_constantes())
    print('Órdenes de Padé con mapas variables', verificar_pade(15))
