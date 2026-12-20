# Un criterio que solo cuenta los pasos que baten récord

[Problema 243](README.es.md) · [English](records.md) · [Prueba formal](lean/Erdos243/Two.lean)

Bajo las [hipótesis de Erdős](README.es.md), escribimos en forma irreducible
$$
 x_n=\sum_{i\ge n}\frac1{a_i}=\frac{p_n}{v_n},\qquad R_n=\max_{i\le n} p_i.
$$
Para $K\ge1$ sea
$$
 E_K(N)=\sum_{n<N}\min\bigl\{R_{n+1}-R_n,\ (p_{n+1}-p_n-K)_+\bigr\},
 \qquad t_+=\max\{t,0\}.
$$
Solo cuenta un paso si alcanza un nuevo máximo. Por ejemplo, si el récord es 100 y el numerador pasa de 90 a 101, se carga una sola unidad a $E_2$. Si pasa de 90 a 99, no se carga nada. Esta definición usa el salto desde la altura real de partida. Es distinta del exceso del incremento del récord estudiado en [la nota anterior](notes/erdos-243-records.md).

**Teorema verificado en Lean.**
$$
 \boxed{\quad a_{n+1}=a_n^2-a_n+1\text{ finalmente}
       \quad\Longleftrightarrow\quad E_2(N)=O(\sqrt{R_N}).\quad}
$$

En particular, basta que $p_{n+1}\le p_n+2$ en los pasos que baten récord a partir de cierto índice. Se admiten recuperaciones de cualquier tamaño por debajo del récord, así como cancelaciones sin cota previa.

## 1. Qué ocurre al reducir las colas

Sea $D_0$ el denominador de $x_0$, $D_{n+1}=a_nD_n$, $C_n=D_nx_n$ y $G_n=\gcd(C_n,D_n)$. Entonces $C_n=G_np_n$ y $D_n=G_nv_n$. Como cada divisor común persiste, $k_n=G_{n+1}/G_n$ es entero. Restando $1/a_n$ obtenemos
$$
 q_n=a_np_n-v_n=k_np_{n+1},\qquad
 k_nv_{n+1}=a_nv_n,\qquad
 \frac{q_n}{p_n}=\frac{C_{n+1}}{C_n}\to1 .
$$
En particular, $\gcd(p_n,p_{n+1})=1$. Si falla la recurrencia, $p_n\to\infty$. En efecto, una subsucesión acotada daría $q_n=p_n$ en índices arbitrariamente grandes. Eso supone un salto nulo de $C_n$, que [fuerza la recurrencia](lean/Erdos243/State.lean) en un índice suficientemente grande.

Si $P$ es primo, divide a $a_n$ o a $v_n$ y falta en $v_{n+1}$, entonces $P\mid k_n$ y $P\mid q_n$. La primera igualdad anterior y la coprimalidad obligan a que $P$ divida **ambos** $a_n,v_n$. Por la segunda, $P^2\mid k_n$. [Reducción y pérdida de un primo](lean/Erdos243/Reduced.lean).

## 2. Cruzar un múltiplo impar

Si un primo impar $P$ divide todos los $v_i$ para $s\le i\le N$, los $p_i$ evitan sus múltiplos. Al superar por primera vez un múltiplo impar de $P$ por encima de $R_s$, un salto de dos unidades tendría dos extremos pares. Es imposible. Cada cruce requiere un salto de tres unidades como mínimo. Los niveles se repiten cada $2P$. Un paso que cruza $b$ niveles cuesta al menos $b$ unidades, pues si $b>1$ tanto el incremento del récord como el salto real miden por lo menos $2P(b-1)+2$.

Así, con $E=E_2$,
$$
 R_N < R_s+2P\bigl(1+E(N)-E(s)\bigr). \tag{1}
$$
[Prueba de la desigualdad periódica](lean/Erdos243/Records.lean).

## 3. Un término sin factores primos pequeños

Para un entero fijo $T>0$ ponemos $H_n=\gcd(D_n,C_n T)$. Siempre $1\le H_n\le TC_n$. Para $d=\gcd(a_n,T)$ se cumple
$$
 d H_n\mid H_{n+1}.
$$
En efecto, $dH_n$ divide a $a_nD_n$, a $a_nC_nT$ y a $D_nT$. El primer número es $D_{n+1}$ y la diferencia de los dos últimos es $C_{n+1}T$. Así, cuando $a_n$ y $T$ comparten algún primo, $H_n$ al menos se duplica.

Fijemos $m$ tan grande que $3C_{n+1}\le4C_n$ para $n\ge m$. Sea $M$ par con $M\ge2C_m$. Alguno de los $2M^2$ términos a partir de $m$ tiene todos sus divisores primos mayores que $M$. De lo contrario, con $T=M!$, la duplicación en cada paso y el crecimiento de $C$ darían
$$
 2^{2M^2}\le H_{m+2M^2}\le M!\,2^{M^2}C_m.
$$
Es imposible. Para $M=2B$ se tiene $M\le2^B$, $M!\le2^{2B^2}$ y $C_m\le B<2^{2B^2}$. [Prueba de este lema](lean/Erdos243/SmallPrime.lean).

## 4. El primo que no podría desaparecer

Supongamos que la recurrencia falla y que $E(n)^2\le L R_n$ finalmente, con $L\ge1$ entero. Como $R_n\le R_0+2n+E(n)$, se sigue $R_n\le2R_0+4n+2L$ para $n$ grande.

Tomamos $m$ suficientemente grande en el §3 y luego $M$ suficientemente grande. Encontramos $i\in[m,m+2M^2)$ y un primo $P\mid a_i$ con $P>M$ y $R_i\le16P^2$. Se tiene $R_{i+1}\le2R_i$, pues $p_{i+1}\le q_i\le2p_i$. Si $P$ permanece en los denominadores desde $i+1$ hasta $n$, por (1)
$$
 R_n\le32P^2+2P(1+E(n))\le(70+8L)P^2 .
$$
Para la última desigualdad, si $E(n)\ge4LP$, entonces $4P E(n)\le R_n$. Si $E(n)<4LP$ la sustitución es directa.

Ya podemos excluir una primera pérdida. Sea $j\ge i$ el primer paso con $P\nmid v_{j+1}$. Tanto para $j=i$ como para $j>i$ tenemos $R_j\le (70+8L)P^2$. El §1 da
$$
 P^2p_{j+1}\le q_j\le2R_j\le2(70+8L)P^2.
$$
Habíamos podido elegir $m$ con $p_{j+1}>2(70+8L)$ para todo $j\ge m$, contradicción. El primo persiste para siempre y la cota de $R_n$ contradice $p_n\to\infty$.

En sentido inverso, la recurrencia hace constante a $C_n$ desde cierto índice y entonces $p_{n+1}\le p_n$. El exceso se estabiliza. [Prueba completa](lean/Erdos243/Two.lean) · [Equivalencia con la formulación del catálogo](lean/Erdos243.lean).

## Qué queda abierto

Por ahora, las dos hipótesis de Erdős solo dan directamente $(p_{n+1}-p_n)_+=o(p_n)$. Queda por deducir una de las condiciones suficientes para toda sucesión del problema. La [nota sobre cuatro unidades](notes/erdos-243-cuatro.md) investiga el siguiente intervalo de tamaños de salto.

El argumento parte de los estados racionales de [Koizumi](https://arxiv.org/abs/2504.05933), de los obstáculos por divisibilidad de [Cook](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf) y de las notas sobre [primos](notes/erdos-243-primos.md) y [récords](notes/erdos-243-records.md).
