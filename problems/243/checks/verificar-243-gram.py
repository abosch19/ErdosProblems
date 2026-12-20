"""Comprobaciones exactas de erdos-243-gram.md. Solo identidades finitas."""
from fractions import Fraction as F
from random import Random


def det(matrix):
    n = len(matrix)
    a = [list(map(F, row)) for row in matrix]
    ans = F(1)
    for i in range(n):
        if not a[i][i]:
            j = next((k for k in range(i+1, n) if a[k][i]), None)
            if j is None:
                return F(0)
            a[i], a[j] = a[j], a[i]
            ans = -ans
        ans *= a[i][i]
        for j in range(i+1, n):
            if a[j][i]:
                q = a[j][i] / a[i][i]
                for k in range(i+1, n):
                    a[j][k] -= q * a[i][k]
    return ans


def cross(x, y):
    return x[0]*y[1] - x[1]*y[0]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def state(rng, r, steps):
    """Tramos enteros, con y sin factores comunes, sin hipótesis asintóticas."""
    g = rng.randint(1, 21)
    C, D = [g*rng.randint(2, 70)], [g*rng.randint(20, 200)]
    Z, a = [[rng.randint(-30, 30) for _ in range(r)]], []
    for _ in range(steps):
        t = D[-1] // C[-1] + rng.randint(1, 3)
        C.append(t*C[-1] - D[-1])
        D.append(t*D[-1])
        a.append(t)
        Z.append([t*x + rng.randint(-7, 7)*C[-1] for x in Z[-1]])
    return C, D, a, Z


def gram(C, a, Z, m, n):
    r, length = len(Z[0]), n-m
    Q = [[sum(F(Z[i][j]*Z[i][k], C[i]*C[i+1]) for i in range(m, n))
          for k in range(r)] for j in range(r)]
    value = C[m]*C[n]*det(Q)
    assert value.denominator == 1 and value >= 0
    M = [[0]*(length+r) for _ in range(length+r)]
    M[0][0] = C[m]*C[m+1]
    for j in range(r):
        M[0][length+j] = M[length+j][0] = Z[m][j]
    for i in range(1, length):
        k = m+i
        M[i][i] = a[k-1]+a[k]
        M[i][i-1] = M[i-1][i] = -a[k-1]*(C[m] if i == 1 else 1)
        for j in range(r):
            diff = Z[k][j] - a[k-1]*Z[k-1][j]
            assert diff % C[k] == 0
            M[i][length+j] = M[length+j][i] = diff//C[k]
    assert det(M) == (-1)**r * value
    return value


def congruences(C, D, a, Z, n):
    b, c, d = [F(cross(Z[i], Z[i+1]), C[i+1]) for i in range(n-1, n+2)]
    L, M = cross(Z[n-1], Z[n+1]), cross(Z[n], Z[n+2])
    assert b.denominator == c.denominator == d.denominator == 1
    assert (L + c*D[n-1]) % C[n] == 0
    assert (L - b*D[n]) % C[n+1] == 0
    assert (d*L+b*M) % C[n+1] == 0
    T = F(L*L+c*c*C[n-1]*C[n+1]+b*b*C[n]*C[n+2], C[n]*C[n+1])
    assert T == gram(C, a, Z, n-1, n+2)


def bilinear(A, x, y):
    a, b, d = A
    return a*x[0]*y[0] + b*(x[0]*y[1]+x[1]*y[0]) + d*x[1]*y[1]


def add_rank_one(A, y):
    a, b, d = A
    u, v = y
    return a+u*u, b+u*v, d+v*v


def adj_mul(A, x):
    a, b, d = A
    return d*x[0]-b*x[1], a*x[1]-b*x[0]


def symdet(A):
    a, b, d = A
    return a*d-b*b


def representation(rng, steps):
    """La parametrización, con I racional variable y pares independientes."""
    I = F(rng.randint(1, 9), rng.randint(1, 6))
    A = [(rng.randint(6, 40), rng.randint(-4, 4), rng.randint(6, 40))]
    Y, Z, h = [], [], []
    while len(Y) < steps:
        y = (rng.randint(-5, 5), rng.randint(-5, 5))
        if not any(y) or (Y and not cross(Y[-1], y)):
            continue
        Y.append(y)
        z = tuple(x/I for x in adj_mul(A[-1], y))
        Z.append(z)
        h.append(dot(z, y))
        A.append(add_rank_one(A[-1], y))
    C = [symdet(a)/I for a in A]
    b = [cross(Z[i], Z[i+1])/C[i+1] for i in range(steps-1)]
    L = [None] + [cross(Z[i-1], Z[i+1]) for i in range(1, steps-1)]
    u = [None] + [cross(Y[i-1], Y[i+1])/I for i in range(1, steps-1)]
    e = [None] + [L[i]-u[i]*C[i] for i in range(1, steps-1)]
    for i in range(steps):
        assert C[i+1] - C[i] == h[i] > 0
        assert tuple(x/I for x in adj_mul(A[i+1], Y[i])) == Z[i]
    for i in range(1, steps-1):
        p, q = b[i-1:i+1]
        assert p*I == cross(Y[i-1], Y[i])
        assert e[i] == q*dot(Z[i-1], Y[i])
        assert (h[i-1]*h[i]-(e[i]/q)**2)/(p*p*C[i]) == I
        assert bilinear(A[i], Z[i-1], Z[i])/C[i] == e[i]/q
        assert L[i]**2+q*q*C[i-1]*C[i+1]+p*p*C[i]*C[i+2] == (
            u[i]**2+p*p+q*q)*C[i]*C[i+1]
        if i+2 < steps:
            assert b[i+1]*e[i]+p*e[i+1] == b[i+1]*u[i]*h[i]



def compression(rng, steps):
    """Tramos de múltiplos de una dirección y saltos no uniformes."""
    I = F(rng.randint(1, 7), rng.randint(1, 4))
    A = (rng.randint(10, 30), rng.randint(-7, 7), rng.randint(10, 30))
    X, U, Y, m, S = [], [], [], [], []
    for _ in range(steps):
        y = (rng.randint(-5, 5), rng.randint(-5, 5))
        while not any(y) or (Y and not cross(Y[-1], y)):
            y = (rng.randint(-5, 5), rng.randint(-5, 5))
        Y.append(y)
        X.append(symdet(A)/I)
        u = tuple(x/I for x in adj_mul(A, y))
        U.append(u)
        m.append(dot(u, y))
        s, total = 0, F()
        for _ in range(rng.randint(1, 7)):
            w = rng.choice([-3, -2, -1, 1, 2, 3])
            S0 = symdet(A)/I
            A = add_rank_one(A, [w*t for t in y])
            total += w*w/(S0*(symdet(A)/I))
            s += w*w
        S.append(s)
        assert symdet(A)/I == X[-1]+s*m[-1]
        assert total == s/(X[-1]*(symdet(A)/I))
        assert tuple(x/I for x in adj_mul(A, y)) == u
    X.append(symdet(A)/I)
    b = [cross(U[i], U[i+1])/X[i+1] for i in range(steps-1)]
    L = [None] + [cross(U[i-1], U[i+1]) for i in range(1, steps-1)]
    u = [None] + [cross(Y[i-1], Y[i+1])/I for i in range(1, steps-1)]
    E = [None] + [(L[i]-u[i]*X[i])/S[i] for i in range(1, steps-1)]
    for i in range(1, steps-1):
        p, q = b[i-1:i+1]
        assert E[i] == q*dot(U[i-1], Y[i])
        assert (m[i-1]*m[i]-(E[i]/q)**2)/(p*p*X[i]) == I
        assert p*U[i+1][0] == u[i]*U[i][0]-q*U[i-1][0]-S[i]*p*q*Y[i][1]
        assert p*U[i+1][1] == u[i]*U[i][1]-q*U[i-1][1]+S[i]*p*q*Y[i][0]
        A, B = F(S[i], S[i+1])*p*p, F(S[i], S[i-1])*q*q
        assert L[i]**2+B*X[i-1]*X[i+1]+A*X[i]*X[i+2] == (
            u[i]**2+A+B)*X[i]*X[i+1]
        if i+2 < steps:
            assert b[i+1]*E[i]+p*E[i+1] == b[i+1]*u[i]*m[i]


def shear(rng):
    A = (rng.randint(7, 20), rng.randint(-5, 5), rng.randint(7, 20))
    Y = (rng.randint(-3, 3), rng.randint(-3, 3))
    a = rng.randint(12, 150)
    C = symdet(A)
    D = (a-1)*C - dot(Y, adj_mul(A, Y))
    assert D > 0
    for _ in range(5):
        S = add_rank_one(A, Y)
        X = symdet(S)
        f = tuple(round(F(a*x, X)) for x in adj_mul(S, Y))
        V = (a*Y[0]-S[0]*f[0]-S[1]*f[1], a*Y[1]-S[1]*f[0]-S[2]*f[1])
        nxt = a*(a-1)+1-2*a*dot(Y, f)+bilinear(S, f, f)
        assert X == a*C-D
        assert (nxt-1)*X-dot(V, adj_mul(S, V)) == a*D
        assert tuple(a*z-X*w for z, w in zip(adj_mul(A, Y), f)) == adj_mul(S, V)
        A, Y, C, D, a = S, V, X, a*D, nxt


if __name__ == "__main__":
    rng = Random(243)
    blocks = 0
    for r in range(1, 5):
        for _ in range(24):
            C, D, a, Z = state(rng, r, 6)
            for i in range(6):
                for j in range(i+1, 7):
                    gram(C, a, Z, i, j)
                    blocks += 1
    for _ in range(250):
        C, D, a, Z = state(rng, 2, 6)
        for n in range(1, 5):
            congruences(C, D, a, Z, n)
        representation(rng, 12)
        compression(rng, 12)
        shear(rng)
    print(f"{blocks} bloques de Gram con 1 a 4 columnas, 1000 ternas enteras, "
          "2500 invariantes racionales, 2500 compresiones y 1250 cambios de base.")
