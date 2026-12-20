# Cuánto deben caer los numeradores si sus récords suben despacio

Nota de investigación sobre el [problema 243 de Erdős](https://erdosproblemaday.com/problem/243). Resultado parcial sin revisión independiente. Se deducen dos desigualdades necesarias para **todo** posible contraejemplo. La segunda mide una sola cancelación, no el producto de todas ellas.

## 1. Enunciado

Sean $a_n$ enteros positivos estrictamente crecientes, $a_{n+1}/a_n^2\to1$, con $\sum 1/a_n$ racional. Escribimos la cola en forma irreducible
$$
 \sum_{j\ge n}\frac1{a_j}=\frac{p_n}{v_n},\qquad R_n=\max_{i\le n}p_i .
$$
Sea $K\ge1$ entero fijo. Definimos el exceso de los aumentos de récord sobre $K-1$ por
$$
 E_K(N)=\sum_{n<N}\big(R_{n+1}-R_n-(K-1)\big)_+,\qquad x_+=\max(x,0).
$$
Un salto de récord de tamaño $K$ aporta 1. Un salto de $K+2$ aporta 3. También definimos
$$
 q_n=a_np_n-v_n,\quad k_n=\gcd(q_n,a_nv_n),\quad G_N=\prod_{n<N} k_n.
$$
Suponiendo que la recurrencia de Sylvester **no** se cumple finalmente, se tiene $p_n\to\infty$ y podemos definir
$$
 \theta_K=\limsup_{N\to\infty}\frac{\log(1+E_K(N))}{\log R_N},
 \quad \sigma=\limsup_{N\to\infty}\frac{\log G_N}{\log R_N},
 \quad \delta=\limsup_{n\to\infty}\frac{\log k_n}{\log R_n}.
$$
Aquí $0\le\theta_K,\delta\le1$ y se permite $\sigma=+\infty$.

**Teorema.** Para cada $K\ge1$ se cumplen simultáneamente
$$
 \boxed{\quad 1-\theta_K\le\frac{2^K-1}{4}\,\sigma,\qquad
        1-\theta_K\le\frac{2^K-1}{2}\,\delta.\quad} \tag{1}
$$

**Consecuencias.**

* Si los récords aumentan finalmente a lo sumo $B$ unidades por paso, para un entero fijo $B\ge1$, entonces, salvo recurrencia final,
  $$
  \delta\ge\frac{2}{2^{B+1}-1},\qquad
  \sigma\ge\frac{4}{2^{B+1}-1}.
  $$
  En particular, para cualquier $0<\epsilon<2/(2^{B+1}-1)$ hay infinitos índices en los que
  $$
    p_{n+1}\le p_n^{\,1-2/(2^{B+1}-1)+\epsilon}.
  $$
  Basta aplicar (1) con $K=B+1$ y usar $q_n/p_n\to1$ y $p_{n+1}=q_n/k_n$.
* Si los récords tienen aumentos acotados y para todo $\epsilon>0$ vale finalmente $p_{n+1}\ge p_n^{1-\epsilon}$, se obtiene la recurrencia de Sylvester. La condición permite cocientes $p_n/p_{n+1}$ no acotados.
* Si $k_n=R_n^{o(1)}$, en un contraejemplo se tendría $\theta_K=1$ para cada $K$. Así, para todo $\eta>0$ y todo $K$ fijo se tendría $E_K(N)\ge R_N^{1-\eta}$ para infinitos $N$. El resultado sigue siendo aplicable cuando los aumentos de récord no tienen cota.

Las ideas de partida son los estados racionales de [Koizumi](https://arxiv.org/abs/2504.05933), la contabilidad por mínimo común múltiplo de [Bado](https://www.researchgate.net/publication/413940355_Prime-Support_Rigidity_and_Primitive_Pseudo-Greedy_Dynamics_Partial_Progress_on_Erdos_Problem_243) y los bloques de enteros prohibidos y la persistencia de potencias de primos de [Cook, §§6–7](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf). Aquí se cuentan cruces repetidos y se cuantifica la diferencia entre cancelaciones acumuladas e individuales.

## 2. Identidades

Restando $1/a_n$ a la cola resulta
$$
 p_{n+1}=q_n/k_n,\qquad v_{n+1}=a_nv_n/k_n,\qquad
 k_n=\gcd(q_n,a_n^2). \tag{2}
$$
La última igualdad usa $a_nv_n\equiv a_n^2p_n\bmod q_n$ y $\gcd(p_n,q_n)=1$. Como $a_{n+1}\ge2a_n$ finalmente, la cola a partir de $n+1$ es $(1+o(1))/a_{n+1}$. Así
$$
 \frac{q_n}{p_n}
 =\frac{a_n^2\sum_{i>n}1/a_i}{a_n\sum_{i\ge n}1/a_i}\to1 .
$$
Si $p_n$ no tendiera a infinito, en una subsucesión tendríamos $q_n=p_n$ por integridad y entonces $p_n=q_n=1$ por coprimalidad. Desde uno de esos índices suficientemente grande, (2) y $q_j/p_j\to1$ propagan ese valor. Las colas serían $1/(a_j-1)$ y al restar $1/a_j$ obtendríamos la recurrencia final. De ahí que en el caso pendiente $p_n\to\infty$.

Pongamos $D_N=v_1\prod_{i<N}a_i$, $C_N=G_Np_N$. Por (2),
$$
 v_N=D_N/G_N,\qquad C_{n+1}/C_n=q_n/p_n\to1.
$$
Así $\log C_N=o(N)$ y también $\log G_N,\log R_N=o(N)$, pues $p_i\le C_i$. Además $E_K(N)\le R_N$ y $k_n\le q_n\le (1+o(1))R_n$. Si $N(X)$ es el primer índice con $p_{N(X)}\ge X$ entonces
$$
 R_{N(X)}=p_{N(X)}=(1+o(1))X \tag{3}
$$
por $p_{n+1}\le q_n$. Finalmente hay una constante $c>0$ con $\log a_i=c2^i+o(1)$. En efecto, $\log a_{i+1}-2\log a_i=o(1)$, y sumar desde $i$ hasta infinito tras dividir por $2^{i+1}$ da la estimación. La positividad se sigue de $a_{i+1}\ge a_i^2/2$ desde un término mayor que 2.

## 3. Contar cruces

Supongamos que en todo el intervalo de índices $s\le i\le N$ los primos distintos $P_1,\ldots,P_K$ dividen a $v_i$. Ninguna altura $p_i$ de ese intervalo puede ser múltiplo de alguno de ellos. El teorema chino del resto produce bloques de longitud $K$ de enteros prohibidos, con inicios $z$ tales que $P_j\mid z+j-1$. Se repiten con período $M=\prod P_j>K$.

Cada bloque contenido estrictamente entre $R_s$ y $R_N$ ha sido saltado por un incremento del récord. Si un mismo incremento salta $b\ge1$ bloques, contiene al menos $bK$ enteros estrictamente entre sus dos extremos. Su contribución al exceso es al menos $bK+1-(K-1)\ge b$. Por tanto
$$
 E_K(N)\ \ge\ \frac{R_N-R_s}{M}-3. \tag{4}
$$
El término fijo deja margen para los extremos. No se supone que los $p_i$ crezcan monótonamente.

## 4. Cancelación acumulada

Fijemos $K$ y sea $\theta_K<\theta<1$. Si $\theta_K=1$ no hay nada que probar. Sea $m$ grande y
$$
 A_m=\prod_{i=m-K+1}^{m} a_i,\qquad
 X=A_m^{1/(1-\theta)},\qquad N=N(X),\qquad s=m+1.
$$
Tenemos $\log X\asymp_K 2^m$ para $\theta$ fijo, mientras que $\log R_s=o(m)$, por lo que $N>s$ y $R_s=o(X)$.

Para cada primo $P\mid D_s$ que divide a **todos** los $v_i$ entre $s$ y $N$, elegimos un elemento de la lista $v_1,a_1,\ldots,a_m$ donde la valoración en $P$ sea máxima. En caso de empate elegimos uno solo. Llamamos marcados a los índices de los $a_i$ elegidos por algún primo. Si hubiera $K$ índices marcados, se podrían tomar sendos primos distintos cuyo producto es a lo sumo $A_m$. Entonces (4) daría $E_K(N)\gg X^\theta$, imposible por (3) y la definición de $\theta_K$. Hay pues a lo sumo $K-1$ índices marcados.

Sea $B_m$ el producto de todos los $a_i$ no marcados entre los $m$ primeros. Afirmamos que
$$
 B_m^2\mid G_N G_s. \tag{5}
$$
Para probarlo, fijemos $P\mid D_s$, y escribamos $d=\nu_P(D_s)$, $e=\nu_P(v_s)$, de modo que $\nu_P(G_s)=d-e$.

* Si el primo persiste, sea $w$ la valoración máxima en la lista. Se tiene $e\le w$ al restar el prefijo con denominador común mínimo. Al menos el elemento que aporta $w$ se ha omitido de $B_m$, incluso si dicho elemento fue $v_1$. Por tanto $\nu_P(B_m)\le d-w\le d-e$, y $G_s\mid G_N$.
* En caso contrario, sea $j\in[s,N]$ con $P\nmid v_j$. Entonces $\nu_P(G_j)=\nu_P(D_j)$. Si $e>0$, alguno de los $a_i$ con $s\le i<j$ tiene valoración al menos $e$. En efecto, si todos tuvieran valoración menor, restar esas fracciones a $p_s/v_s$ conservaría la valoración $e$ del denominador reducido, por unicidad del término con denominador de máxima valoración. Por ello $\nu_P(G_N)\ge d+e$, desigualdad válida también para $e=0$. Al sumar $d-e$ se obtienen $2d$ unidades de valoración.

Esto prueba (5). Como $\log G_s=o(m)$ y los $a_i$ son crecientes,
$$
 \log G_N\ge 2\sum_{i=1}^{m-K+1}\log a_i-o(m).
$$
El cociente entre esta última suma multiplicada por 2 y $\log A_m$ tiende a $4/(2^K-1)$ por el crecimiento de $\log a_i$. Dividimos por $\log R_N\sim\log A_m/(1-\theta)$ y hacemos $\theta\downarrow\theta_K$. Resulta la primera desigualdad de (1).

## 5. Cancelación individual

La idea es conservar al menos $K$ primos cuyos costes de primera pérdida sean cercanos en escala logarítmica.

Si $P$ tiene valoración $e\ge1$ en $v_i$ y su valoración disminuye en $v_{i+1}$, entonces $P^{e+1}\mid k_i$. En efecto, si $f=\nu_P(a_i)\ne e$, por coprimalidad $\nu_P(q_i)=\min(f,e)$ y (2) impide que la valoración disminuya. Si $f=e$, para que disminuya se necesita $\nu_P(k_i)>e$.

Sea $L_i=\operatorname{mcm}(v_1,a_1,\ldots,a_{i-1})$. El entero $D_i/L_i$ divide a $G_i$ y se multiplica en cada paso por $\gcd(a_i,L_i)$. Como $\log G_i=o(i)$, hay solo $o(m)$ índices $i\le m$ en que ese máximo común divisor no sea 1. En cada uno de los demás índices $k_i=1$ y $a_i\mid v_{i+1}$. Sus multiplicadores son coprimos dos a dos.

Tomemos $m$ grande y usemos de estos índices solo los de $[\lceil\varepsilon m\rceil,m]$, para $\varepsilon>0$ pequeño y fijo. Por cada uno elegimos la mayor potencia prima $P^e$ que divide al multiplicador y escribimos $x=(e+1)\log P$. Los primos elegidos son distintos. Hay constantes $c_1,c_2>0$ independientes de $m$ para las cuales
$$
 c_1\varepsilon m\le x\le c_2 2^m.
$$
Para la cota inferior, si $B=P^e$ entonces $\log a_i\le B\log B$ y $\log a_i\gg 2^i$, luego $B\ge 2^{i/2}$ finalmente. Para la superior basta $x\le2\log a_i$.

Ordenemos los valores $x_1\le\cdots\le x_l$, con $l=(1-\varepsilon)m+o(m)$. Dado $\rho>2$, elegimos $\varepsilon$ tan pequeño que $\rho^{1-\varepsilon}>2$. Un índice $j$ donde $x_j/\rho^j$ es máximo no puede estar entre los últimos $K-1$ lugares para $m$ grande. En esos lugares el cociente es $O_K(2^m/\rho^l)=o(1)$, mientras que el primero tiende a infinito. Por tanto
$$
 x_{j+h}\le \rho^h x_j\quad(0\le h<K),\qquad
 \log M\le A x_j,\quad A=\frac{1+\rho+\cdots+\rho^{K-1}}2, \tag{6}
$$
donde $M$ es el producto de esos $K$ primos. Usamos $\log P\le x/2$.

Para $\eta>0$ fijo ponemos $X=\exp(x_j/(\delta+2\eta))$, $N=N(X)$ y $s=m+1$. Por $\log R_s=o(m)$ se cumple $N>s$ y $R_s=o(X)$. Desde los índices de incorporación de las potencias hasta $N-1$, se cumple
$$
 \log k_i\le(\delta+\eta)\log R_i
       \le(\delta+\eta)\log X < x_j .
$$
Los índices de incorporación tienden a infinito y todos son anteriores a $N$. Así ninguna de las potencias elegidas puede perder siquiera un exponente. Los $K$ primos dividen simultáneamente a todos los $v_i$ desde $s$ hasta $N$.

Si $1-A(\delta+2\eta)>0$, (4) y (6) dan $E_K(N)\gg X^{1-A(\delta+2\eta)}$. Luego $\theta_K\ge1-A(\delta+2\eta)$ por (3). Si el miembro derecho no es positivo la misma desigualdad es trivial. Haciendo $\eta\downarrow0$ y $\rho\downarrow2$ queda la segunda desigualdad de (1).

## 6. El límite del argumento

La convergencia $q_n/p_n\to1$ solo da $J_n=p_{n+1}-p_n\le o(p_n)$ en el sentido de que $(J_n)_+/p_n\to0$. Todavía permite que el exceso acumulado tenga exponente 1 para cada $K$ fijo. Por ejemplo, como mero modelo numérico de tamaños, $p_n=n^2$ tendría $\theta_K=1$ para todo $K$ y $(J_n)_+/p_n\to0$. No se afirma que ese modelo satisfaga (2) ni que sea una trayectoria del problema. Para concluir haría falta una restricción aritmética adicional que descarte el régimen permitido por (1).
