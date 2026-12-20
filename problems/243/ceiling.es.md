# Independencia con pesos redondeados hacia arriba

[Problema 243](README.es.md) · [English](ceiling.md) · [Enunciado en Lean](lean/Erdos243/Partitions.lean)

Suponemos únicamente las [hipótesis del problema 243](README.es.md). Para $\gamma>0$ racional definimos
$$
 x_n=\sum_{i\ge n}\frac1{a_i},\quad
 W_n=\frac{\prod_{i<n}a_i}{a_n},\quad
 B_n=\left\lceil\frac{a_n+1}{W_n^\gamma}\right\rceil.
$$

**Teorema.** Si $c_n$ es una sucesión acotada de enteros, entonces $\sum_n c_n B_n x_{n+1}$ converge absolutamente y
$$
 \boxed{\quad\sum_n c_n B_n x_{n+1}\in\mathbb Q
       \quad\Longleftrightarrow\quad c_n=0\text{ finalmente}.\quad}
$$

Por tanto, si los índices se reparten en conjuntos infinitos $I_j$, los números
$$
 1,\qquad T_j=\sum_{n\in I_j} B_n x_{n+1}
$$
son linealmente independientes sobre $\mathbb Q$. Por ejemplo, para $\gamma=1/2$, las sumas sobre pares e impares son irracionales y ninguna combinación racional no trivial de ambas tiene valor racional. Se admiten infinitas partes. Una relación lineal solo usa un número finito de ellas.

La [clasificación](lean/Erdos243/Ceiling.lean) y la [independencia para particiones](lean/Erdos243/Partitions.lean) están verificadas en Lean. Son válidas tanto si se cumple la recurrencia de Sylvester como si existiera un contraejemplo.

## 1. Por qué importa el desplazamiento de una unidad

Escribimos $x_0=p/q$ en forma irreducible, $D_n=q\prod_{i<n}a_i$ y $C_n=D_n x_n$. Entonces $C_n$ es entero positivo y $C_{n+1}/C_n\to1$. En particular $\log C_n=o(n)$. El límite de Erdős implica $a_nx_n\to1$, $a_n^2x_{n+1}\to1$ y crecimiento de $a_n$ más rápido que cualquier progresión geométrica.

Sea $F_n=(q/C_n)^\gamma$. Se tiene $0<F_n\le q^\gamma$ y
$$
 \frac1{W_n^\gamma}=F_n(a_n x_n)^\gamma,\qquad
 (a_n+1)(a_nx_n)^\gamma-a_n\longrightarrow 1+\gamma.
$$
Para el segundo límite, se usa $a_n x_n=1+a_nx_{n+1}$ y la derivada de $u^\gamma$ en $u=1$. Al redondear hacia arriba, con $L=1+\gamma/2>1$, obtenemos finalmente
$$
 L F_n\le B_n-a_nF_n\le(2+\gamma)q^\gamma+1. \tag{1}
$$
Así $B_n=O(a_n)$ y la serie converge absolutamente por comparación con $\sum 1/a_n$. En [Ceiling.lean](lean/Erdos243/Ceiling.lean) estas estimaciones se llaman `ceiling_limit` y `ceiling_estimate`.

## 2. Una igualdad exacta

Si la suma es $u/v$ con $v>0$, ponemos
$$
 z_n=vD_n\sum_{i\ge n}c_i B_i x_{i+1}.
$$
Se cumple $z_0=qu$ y
$$
 z_{n+1}=a_nz_n-vc_n B_n C_{n+1}. \tag{2}
$$
Por tanto $z_n$ es entero y, por la misma comparación con las colas de $\sum 1/a_n$, $|z_n|=O(C_n)$. Despejando en (2) y usando (1),
$$
 \frac{z_n}{C_{n+1}}=vc_n F_n+O(1/a_n).
$$

Escribimos $\gamma=k/t$ con $k,t$ enteros positivos. Ambos lados de la aproximación están acotados, de modo que al elevarlos a $t$ la diferencia sigue siendo $O(1/a_n)$. Por consiguiente, el entero
$$
 C_n^k z_n^t-q^k(vc_n C_{n+1})^t
   =O\left(\frac{C_n^k C_{n+1}^t}{a_n}\right)
$$
tiende a cero y acaba siendo cero. Tomar valores absolutos evita cualquier ambigüedad de signo para $t$ par. Resulta
$$
 |z_n|=v |c_n| C_{n+1}F_n\quad\text{finalmente}. \tag{3}
$$
[Prueba formal del paso a la igualdad](lean/Erdos243/Powers.lean).

## 3. La contradicción

Por (1), (2), (3) y la desigualdad triangular inversa,
$$
 |z_{n+1}|\ \ge\ v |c_n| B_n C_{n+1}-a_n |z_n|\ \ge\ L|z_n|.
$$
Cualquier valor no nulo a partir de ese momento produciría crecimiento geométrico. Esto contradice $|z_n|=O(C_n)$ y $\log C_n=o(n)$. Luego $z_n$ acaba siendo cero y (3) da $c_n=0$ finalmente. El recíproco se sigue de que cada $x_n$ es racional.

Para obtener la independencia, se eliminan los denominadores de una supuesta relación y se asigna a $c_n$ el coeficiente entero de la clase a la que pertenece $n$. El teorema obliga a que desaparezcan todos esos coeficientes, pues cada clase es infinita. También desaparece el término constante.

**Alcance.** Este resultado no decide si la recurrencia es inevitable. Para exponentes enteros se obtiene una [extensión sobre independencia algebraica](notes/erdos-243-techos.md) mediante argumentos adicionales en papel.
