# Saltos de récord, cancelaciones y factorización

Nota de investigación sobre el [problema 243](../README.es.md). El [criterio de dos unidades](../records.es.md) y la desigualdad periódica (2) de esta nota están demostrados en Lean. Las deducciones asintóticas de los §§3 y 4 son un borrador para revisión.

## 1. Resultado

Usamos las hipótesis de Erdős, con índices a partir de 1. Sea $p_i/v_i$ la fracción irreducible de la cola $\sum_{j\ge i}1/a_j$. Escribimos
$$
 q_i=a_i p_i-v_i,\quad k_i=\gcd(q_i,a_iv_i),\quad G_N=\prod_{i<N} k_i,
 \quad J_i=p_{i+1}-p_i,\quad R_i=\max_{j\le i}p_j.
$$
Para medir las subidas mayores que cuatro en los pasos que baten récord, sea
$$
 E(N)=\sum_{i<N}\min\bigl\{R_{i+1}-R_i,(J_i-4)_+\bigr\}.
$$
Por ejemplo, un salto de ocho unidades que supera en dos el récord anterior aporta dos. Los pasos que no lo superan aportan cero. Esta medición es distinta de [la basada solo en la diferencia entre récords](erdos-243-records.md).

Supongamos que la recurrencia de Sylvester falla. Entonces $p_i\to\infty$ y podemos definir
$$
 \theta=\limsup_N\frac{\log(1+E(N))}{\log R_N},\qquad
 \delta=\limsup_i\frac{\log k_i}{\log R_i},\qquad
 \sigma=\limsup_N\frac{\log G_N}{\log R_N}.
$$
Se tiene $0\le\theta,\delta\le1$, y $\sigma$ puede ser infinito.

**Teorema.** En cualquier contraejemplo,
$$
 \boxed{\qquad \delta\ge\frac{2(1-\theta)}3,\qquad
                  \sigma\ge\frac{4(1-\theta)}3.\qquad} \tag{1}
$$
Hay además una restricción sobre el número de factores primos distintos $\omega(a_i)$ y los exponentes con los que aparecen, dada en (5).

Si $J_i\le4$ para todos los pasos suficientemente tardíos que baten récord, entonces $\theta=0$. En ese caso,

* para cada $\epsilon>0$ se cumple $p_{i+1}\le p_i^{1/3+\epsilon}$ infinitas veces,
* si $\delta<1$, entonces $\limsup_m m^{-1}\sum_{i\le m}\omega(a_i)\le\log 2/\log(2/\delta-1)$,
* si $\delta=2/3$, los $a_i$ que son primos tienen densidad uno,
* si todos los $a_i$ suficientemente grandes tienen al menos dos primos distintos, entonces $\delta\ge2/(1+\sqrt2)$.

La primera afirmación usa $p_{i+1}=q_i/k_i$, $q_i/p_i\to1$ y $R_i\ge p_i$. Las restantes se deducen del §4. La misma lista vale si $\theta=0$ por otro motivo.

## 2. Dos primos bastan

Sean $P,Q>3$ primos distintos que dividen todos los $v_i$ para $s\le i\le N$. Entonces
$$
 R_N < R_s+6PQ\bigl(1+E(N)-E(s)\bigr). \tag{2}
$$

Por el teorema chino del resto hay niveles $u$ con
$$
 6\mid u,\qquad P\mid u-1,\qquad Q\mid u+1,
$$
espaciados cada $6PQ$. Las dos alturas $u-1,u+1$ están prohibidas. Los extremos de cada paso son coprimos, ya que $p_{i+1}\mid q_i$ y $\gcd(p_i,q_i)=1$.

Consideremos el primer cruce de $u>R_s$ desde abajo, con $p_i<u\le p_{i+1}$. Si el salto fuese como máximo cuatro y se aterrizara en $u$, las tres posibles alturas de partida $u-2,u-3,u-4$ tendrían un factor común con $u$. Si se aterrizara más arriba, la única posibilidad sería ir de $u-2$ a $u+2$, dos números pares. Esto prueba que el salto debe ser de al menos cinco.

Al primer cruce corresponde un récord nuevo. Un paso que cruza por primera vez $b\ge1$ niveles aporta al menos $b$ al exceso. Para $b=1$ ya se ha probado. Para $b\ge2$ tanto el incremento del récord como el salto real son mayores que $(b-1)6PQ$. Así se obtiene (2). [Código Lean de `crossing_four` y `two_prime_bound`](../lean/Erdos243/Records.lean).

Para lo que sigue recordemos los [hechos preliminares](erdos-243-records.md) que solo usan las condiciones del problema. Con $D_s=v_1\prod_{i<s}a_i$ y $L_s=\operatorname{mcm}(v_1,a_1,\ldots,a_{s-1})$ se tiene
$$
 v_s=D_s/G_s,\quad v_s\mid L_s,\quad
 \sum_{i<s}\log\gcd(a_i,L_i)=\log(D_s/L_s)\le\log G_s=o(s).
$$
También $\log R_s=o(s)$ y $\log a_i=c2^i+o(1)$ con $c>0$. Para el primer índice $N(X)$ con $p_{N(X)}\ge X$ se tiene $R_{N(X)}\sim X$ al crecer $X$, por $p_{i+1}\le q_i\sim p_i$.

Suponemos $\theta<1$ y fijamos $\theta<\tau<1$. Si $R_s=o(X)$ y $PQ\le X^{1-\tau}$, los dos primos no pueden persistir de $s$ a $N(X)$ para $X$ suficientemente grande en esa familia. De lo contrario, (2) daría $E(N(X))\gg X^\tau$, contradicción. La afirmación es uniforme si la cota $R_s=o(X)$ lo es.

## 3. Cancelaciones acumuladas

Tomamos $s=m+1$, $A_m=a_{m-1}a_m$, $X=A_m^{1/(1-\tau)}$ y $N=N(X)$. Tenemos $R_s=o(X)$. Diremos que $P\mid D_s$ persiste si divide todos los $v_i$ de $s$ a $N$. Para cada primo persistente elegimos un elemento de $v_1,a_1,\ldots,a_m$ en el que su exponente sea máximo. Marcamos los $a_i$ elegidos. Los primos mayores que 3 marcan a lo sumo un índice en total, pues dos índices distintos darían dos primos con producto $\le A_m$, contra el §2.

Los primos 2 y 3 solo aparecen en $o(m)$ términos hasta $m$ por la estimación de $\log(D_s/L_s)$, aparte de su primera aparición. Por tanto hay una subsucesión de $m$ con un tramo final de longitud tendiendo a infinito en el que todos los términos son coprimos con 6. Para verla, para cada longitud fija $l$ los $m$ con un múltiplo de 2 o 3 entre los últimos $l$ índices tienen densidad cero. A lo largo de la subsucesión, los índices elegidos por 2 y 3 aportan $o(2^m)$ a la suma de logaritmos.

Para el producto $B_m$ de los $a_i$ sin marcar se tiene
$$
 B_m^2\mid G_NG_s,\qquad
 \log B_m\ge\sum_{i=1}^{m-1}\log a_i-o(2^m). \tag{3}
$$
Para la divisibilidad, sea $d=\nu_P(D_s)$ y $e=\nu_P(v_s)$. Si $P$ persiste, su exponente máximo en la lista es al menos $e$ porque $v_s\mid L_s$. Al omitir el elemento elegido, $\nu_P(B_m)\le d-e=\nu_P(G_s)$ y $G_s\mid G_N$. Si no persiste, en algún índice $j\in[s,N]$ se cumple $\nu_P(G_j)=\nu_P(D_j)$. Para $e>0$ la desaparición exige algún $a_i$ con $s\le i<j$ y $\nu_P(a_i)\ge e$. En efecto, restar fracciones con exponentes estrictamente menores conservaría el exponente $e$ en el denominador reducido. Así, $\nu_P(G_N)\ge d+e$, desigualdad también válida para $e=0$. Sumando $d-e$ se obtienen $2d$ unidades de valoración.

Por (3), al dividir por $\log R_N\sim\log A_m/(1-\tau)$ y usar $\log G_s=o(m)$, resulta
$$
 \sigma\ge (1-\tau)\lim_m
 \frac{2\sum_{i<m}\log a_i}{\log a_{m-1}+\log a_m}
 =\frac{4(1-\tau)}3.
$$
Hacemos $\tau\downarrow\theta$.

## 4. Cancelaciones individuales y factores de los términos

Como $\theta<1$, se tiene $E(s)=o(R_s)$. Sumando las ganancias de récord resulta $R_s\le R_1+4s+E(s)$, luego $R_s=O(s)$.

Fijamos $D>\delta/(1-\theta)$, elegimos $\tau>\theta$ suficientemente próximo a $\theta$ y $\eta>0$ con $\delta+\eta<D(1-\tau)$. Para cada primo $P>m^{3/4}$ divisor de $D_{m+1}$, sea $e(P)$ su exponente en el **primer** $a_i$ donde aparece. Para $m$ grande todos estos primos son ajenos a $v_1$. Definimos
$$
 x(P)=\log P,\qquad w(P)=(e(P)+1)x(P).
$$
El primo entra en $v_{i+1}$ con exponente $e(P)$. En la primera disminución de ese exponente, incluso si primero había aumentado, se cumple $\log k_j\ge w(P)$. En efecto, si $\nu_P(v_j)=e>0$ y $\nu_P(a_j)=f\ne e$, entonces $\nu_P(q_j)=\min(e,f)$, por lo que $\nu_P(k_j)\le f$ y el exponente no disminuye. Con $f=e$ una disminución requiere $\nu_P(k_j)\ge e+1$.

Para dos de estos primos distintos $P,Q$, afirmamos que, uniformemente para $m$ grande,
$$
 \min\{w(P),w(Q)\}\le D\bigl(x(P)+x(Q)\bigr). \tag{4}
$$
En efecto, sea $X=(PQ)^{1/(1-\tau)}$, $N=N(X)$ y $s=m+1$. Se cumple $X\ge m^{3/2}$ y $R_s=O(m)$. Las primeras apariciones tienden a infinito uniformemente porque cada prefijo finito tiene solo un número finito de divisores primos. Desde esas apariciones y antes de $N$, tenemos
$$
 \log k_j\le(\delta+\eta)\log R_j\le(\delta+\eta)\log X
   <D\log(PQ).
$$
Si (4) fallara, persistirían ambos primos hasta $N$, lo que contradice el §2.

De aquí sale la cota
$$
 \boxed{\quad\sum_{\substack{P\mid D_{m+1},\ P>m^{3/4}\\ P\ {\rm primo}}}
 \log\max\left\{1,\frac{e(P)+1}{D}-1\right\}
 \le m\log 2+O_D(1).\quad} \tag{5}
$$
La constante puede depender de la trayectoria. Conservamos solo los sumandos positivos y ordenamos sus primos por $w(P_1)\le\cdots\le w(P_l)$. Aplicamos (4) a cada par consecutivo. Con $x_i=x(P_i)$ y $e_i=e(P_i)$ obtenemos
$$
 x_{i+1}\ge\left(\frac{e_i+1}{D}-1\right)x_i .
$$
Para incluir el último término basta poner $x_{l+1}=2\log a_m/D$, pues $w(P_l)\le2\log a_m$. Multiplicamos, usamos $x_1\ge1$ para $m$ grande y $\log a_m=O(2^m)$. Si la lista es vacía, (5) es inmediata.

El número de primos de la suma, contando también los de peso cero, es
$$
 \sum_{i\le m}\omega(a_i)-o(m)\ \ge\ m-o(m).
$$
Hay a lo sumo $m^{3/4}$ primos distintos bajo el corte. Las apariciones repetidas, contadas por primo y por índice, son a lo sumo $\log(D_{m+1}/L_{m+1})/\log 2=o(m)$. Para $D<1$ cada primo incluido cuesta al menos $\log(2/D-1)>0$ en (5). En consecuencia $2/D-1\le2$. Si $\delta/(1-\theta)<2/3$, podríamos elegir $D$ entre ambos valores, contradicción. Esto concluye (1).

Cuando $\delta/(1-\theta)<1$, el mismo recuento da
$$
 \limsup_m\frac1m\sum_{i\le m}\omega(a_i)
 \le\frac{\log 2}{\log(2(1-\theta)/\delta-1)} .
$$
En el caso límite $\delta/(1-\theta)=2/3$, esta cota es 1, por lo que solo $o(m)$ términos tienen más de un primo distinto. Además un exponente $e(P)\ge2$ cuesta al menos $\log(3/D-1)$, una cantidad que supera $\log(2/D-1)$ por una constante positiva uniforme cerca de $D=2/3$. Haciendo $D\downarrow2/3$ en (5) se deduce que hay $o(m)$ primeros exponentes mayores que uno entre los primos incluidos. Sumando las repeticiones y los primos pequeños descartados, solo $o(m)$ de los $a_i$ dejan de ser primos.

## 5. Qué falta

La desigualdad (2) solo requiere coprimalidad y dos divisores persistentes. Para demostrar la conjetura mediante estas restricciones habría que excluir simultáneamente las caídas grandes y el caso $\theta=1$. Tampoco se sabe que la sucesión del problema esté obligada a tener muchos términos compuestos.

La [comprobación finita](../checks/verificar-243-cuatro.py) ensaya las desigualdades discretas y el producto telescópico. La estimación (3) adapta la prueba de [cancelación acumulada](erdos-243-records.md), basada en el argumento del mínimo común múltiplo de [Bado](https://www.researchgate.net/publication/413940355_Prime-Support_Rigidity_and_Primitive_Pseudo-Greedy_Dynamics_Partial_Progress_on_Erdos_Problem_243). Las identidades de colas y la persistencia se relacionan con [Koizumi](https://arxiv.org/abs/2504.05933) y [Cook](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf).
