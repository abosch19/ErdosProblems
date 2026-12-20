# Factores primos nuevos en todos los pasos suficientemente tardíos

**Resultado parcial para el [problema 243 de Erdős](https://erdosproblemaday.com/problem/243).** Nota de trabajo sin revisión independiente. El método usa dos pasos de la recurrencia de las colas y una cota efectiva para ecuaciones hiperelípticas. El resultado se refiere a cada índice suficientemente grande, incluso cuando hay cancelaciones.

Para $m\ne0$ entero, denotemos por $\operatorname{sf}(m)$ el producto de los primos que aparecen con exponente impar en $|m|$. No es, en general, el producto de todos los primos divisores de $m$. Usamos logaritmos naturales y ponemos
$$
 \kappa=\frac{\log 2}{50\cdot4^4}=\frac{\log 2}{12800}.
$$

## 1. Resultado

Sean $a_1<a_2<\cdots$ enteros positivos, $a_{n+1}/a_n^2\to1$ y $\sum_n 1/a_n$ racional de denominador $q$. Escribimos
$$
 D_n=q\prod_{i<n}a_i,\qquad
 B_n(m)=\prod_{\substack{\ell\text{ primo},\ \ell\nmid D_n\\
                       \nu_\ell(a_n-m)\text{ impar}}}\ell.
$$
Para $0\le\theta<\kappa$ se cumple
$$
 \liminf_{n\to\infty}
 \min_{m\in\mathbb Z,\ |m|\le e^{\theta n}}
 \frac{\log\operatorname{sf}(a_n-m)}n\ \ge\ \kappa. \tag{1}
$$
Todos los argumentos de $\operatorname{sf}$ son positivos desde cierto índice.

Con la misma uniformidad, para $m\ne1$ se tiene
$$
 \liminf_{n\to\infty}
 \min_{\substack{m\in\mathbb Z,\ |m|\le e^{\theta n}\\m\ne1}}
 \frac{\log B_n(m)}n\ \ge\ \kappa-\theta. \tag{2}
$$
Si la recurrencia de Sylvester **no** se cumple finalmente, (2) vale incluyendo $m=1$. Si se cumple finalmente, $B_n(1)=1$ desde cierto índice.

En particular, $a_n$ tiene en cada paso suficientemente tardío un primo de exponente impar que no dividía a $q$ ni a ningún término anterior. El producto de todos esos primos es al menos $\exp((\kappa-o(1))n)$. Como consecuencia, ningún producto no vacío de términos distintos de una cola suficientemente tardía puede ser un cuadrado. Basta tomar el mayor índice del producto.

En un hipotético contraejemplo, lo mismo que se exige de $a_n$ en relación con el prefijo se exige, en cada paso, de $a_n-1$. Por tanto la ausencia de dichos factores en $a_n-1$ en infinitos índices basta para deducir la recurrencia bajo racionalidad. Esta última condición no está entre las hipótesis del problema.

## 2. Cota externa que se utiliza

La especialización a $\mathbb Q$ y a la única plaza infinita del [teorema 2.2, fórmula (2.6), de Bérczes, Evertse y Győry](https://arxiv.org/html/1301.7168) dice lo siguiente. Si $F\in\mathbb Z[X]$ de grado $d\ge3$ no tiene raíces múltiples, $b\in\mathbb Z\setminus\{0\}$ y $F(x)=b y^2$ con $x,y$ enteros, entonces
$$
 \log\max(1,|x|)\le (4d)^{212d^4}\,\max(1,\|F\|_\infty,|b|)^{50d^4}. \tag{3}
$$
Aquí $\|F\|_\infty$ es el máximo de los valores absolutos de los coeficientes. Es importante que la cota se refiere al logaritmo del tamaño de $x$ y que $F$ y $b$ pueden variar. El discriminante del cuerpo base es 1, no se usan plazas finitas y la altura conjunta de (2.2) en esa referencia se reduce al logaritmo del máximo indicado.

## 3. Una cuártica sin raíces múltiples

Definamos las [colas enteras de Koizumi](https://arxiv.org/abs/2504.05933)
$$
 C_n=D_n\sum_{j\ge n}\frac1{a_j},\qquad d_n=C_{n+1}/C_n.
$$
Son enteros los $C_n$ por sustracción del prefijo. Se tiene $C_{n+1}=a_n C_n-D_n$ y $D_{n+1}=a_nD_n$. Como la cola vale $1/a_n+O(a_n^{-2})$, obtenemos $d_n\to1$ y $\log C_n=o(n)$. Además $\log a_j=c2^j+o(1)$ con $c>0$. En efecto, se suman las diferencias de $2^{-j}\log a_j$ usando $\log a_{j+1}-2\log a_j=o(1)$ y se obtiene la positividad de $c$ a partir de $a_{j+1}\ge a_j^2/2$ para $j$ grande.

La eliminación de $D_n$ da
$$
 a_{j+1}=f_j(a_j),\qquad f_j(X)=X^2/d_j-X+d_{j+1}. \tag{4}
$$
Los polinomios $f_j$ tienden coeficiente a coeficiente a $f(X)=X^2-X+1$. Su punto crítico es $d_j/2$ y su valor crítico es $\beta_j=d_{j+1}-d_j/4\to3/4$.

Sean $P_n=f_{n-1}\circ f_{n-2}$ y $T_n$ el menor entero positivo que elimina los denominadores de sus coeficientes. Como solo se usan dos pasos y $\log C_j=o(j)$, se tiene $\log T_n=o(n)$. Los únicos valores críticos finitos posibles de $P_n$ son $\beta_{n-1}$ y $f_{n-1}(\beta_{n-2})$, por la regla de la cadena. Tienden respectivamente a $3/4$ y $13/16$, ambos estrictamente entre 0 y 1. Así, desde cierto índice, **para todo entero** $m$, el polinomio
$$
 F_{n,m}(X)=T_n(P_n(X)-m)
$$
es una cuártica entera sin raíces múltiples. Además $\log\max(1,\|F_{n,m}\|_\infty)\le \theta n+o(n)$ uniformemente para $|m|\le e^{\theta n}$.

## 4. Demostración de (1) y (2)

Escribimos $a_n-m=s y^2$, donde $s=\operatorname{sf}(a_n-m)$. Por (4),
$$
 F_{n,m}(a_{n-2})=T_n s y^2 .
$$
En (3) tomamos $d=4$, $x=a_{n-2}$ y $b=T_n s$. Tras tomar logaritmos resulta
$$
 (n-2)\log 2+O(1)\le
 O(1)+12800\max\{\theta n+o(n),\log s+o(n)\}.
$$
Como $\theta<\kappa$, se obtiene (1).

La identidad $D_n=a_nC_n-C_{n+1}$ implica
$$
 \gcd(a_n-m,D_n)\mid C_{n+1}-m C_n. \tag{5}
$$
Para $m\ne1$ el miembro derecho no se anula desde cierto índice, pues $d_n\to1$. Su módulo es a lo sumo $\exp(\theta n+o(n))$. Al quitar de $s$ los primos que ya están en $D_n$ perdemos a lo sumo ese factor por (5), lo cual da (2).

Si $C_{n+1}=C_n$ en un índice suficientemente grande, entonces $C_n\mid D_n$ y $C_{n+2}$ es un múltiplo de $C_{n+1}$ con cociente menor que $3/2$. Es el mismo valor, y por inducción se cumple la recurrencia de Sylvester a partir de entonces. Por eso, si falla la conclusión, (5) funciona también con $m=1$. En el sentido contrario, en una cola de Sylvester la suma de la cola es $1/(a_n-1)$ por telescopaje, y $D_n=(a_n-1)C_n$. Esto da $B_n(1)=1$.

## 5. Qué ocurre después con los primos nuevos

Una consecuencia es una cota para la parte libre de cuadrados del denominador reducido $v_N$ de la cola de la serie en $N$:
$$
 \liminf_{N\to\infty}\frac{\log\operatorname{sf}(v_N)}{N^2}
 \ \ge\ \frac{\kappa}{2}. \tag{6}
$$
Para comprobarla, sean $L_N=\operatorname{mcm}(q,a_1,\ldots,a_{N-1})$ y $G_N=D_N/v_N=\gcd(C_N,D_N)$. Tenemos $v_N\mid L_N$ y $D_N/L_N\mid G_N$, donde $\log G_N=o(N)$. El producto de los $B_i(0)$ para $i<N$ es libre de cuadrados al estar constituido por primos nuevos. Cada primo de ese producto que vuelva a aparecer antes de $N$ divide a $D_N/L_N$. Los restantes tienen exponente impar en $D_N$, y si se pierde esa paridad en $v_N$ deben dividir a $G_N$. Así, del producto de los $B_i(0)$ se pierde a lo sumo un factor $G_N$. La suma de (2) para $m=0$ y $\theta=0$ da (6).

De hecho se puede comenzar la suma en cualquier $r<N$, obteniendo la cota simultánea
$$
 \log\operatorname{sf}(v_N)\ge\sum_{r\le i<N}\log B_i(0)-\log G_N.
$$
En particular, para cualquier $\epsilon>0$ y todo $i$ suficientemente grande, al menos un primo nuevo de exponente impar aportado por $a_i$ mantiene exponente impar en $v_N$ para cada $i<N\le i/\epsilon$ si $0<\epsilon<1$. Para ver que puede elegirse el mismo primo, se descartan de una sola vez todos los divisores de $G_{\lfloor i/\epsilon\rfloor}$. El producto de estos descartes es $\exp(o(i))$ y no agota $B_i(0)$. El hecho de que $G_N$ crece en divisibilidad se sigue directamente de las dos identidades de las colas.

## 6. Detección de cuadrados de polinomios de grado acotado

Hay una extensión que precisa por qué la composición funciona. Para un entero fijo $k\ge1$, sea $F_n\in\mathbb Z[X]$ no nulo de grado a lo sumo $k$, con $\log\max(1,\|F_n\|_\infty)=o(n)$. Como $a_n$ crece doblemente exponencialmente, $F_n(a_n)\ne0$ finalmente. Póngase $\beta=\beta_{n-1}$.

Si $F_n$ no es de una de las dos formas
$$
 c V(X)^2,\qquad c(X-\beta)V(X)^2,
 \qquad c\in\mathbb Q^*,\ V\in\mathbb Q[X],
$$
entonces, para esos índices,
$$
 \log\operatorname{sf}(F_n(a_n))\ge
 \left(\frac{\log 2}{50(8k)^4}-o(1)\right)n. \tag{7}
$$
En cualquiera de las dos formas excepcionales, $\log\operatorname{sf}(F_n(a_n))=o(n)$, interpretando las afirmaciones a lo largo de los índices correspondientes.

En efecto, compongamos $F_n$ con $Q_n=f_{n-1}\circ f_{n-2}\circ f_{n-3}$. Las tres imágenes posibles de los puntos críticos de $Q_n$ tienden a $f(1/2), f^2(1/2), f^3(1/2)$, que son distintas porque $f$ es estrictamente creciente en $(1/2,1)$, $f(x)>x$ allí y $f(x)<1$. Por tanto esas tres imágenes son distintas para $n$ grande.

Si $F_n$ no tiene una forma excepcional, existe alguna raíz $\gamma\ne\beta$ de multiplicidad impar. En la primera inversión de $Q_n(X)=\gamma$ hay dos valores distintos. En las otras dos inversiones puede haber una coincidencia de raíces por criticidad en a lo sumo uno de los dos niveles. Si la hay en el segundo nivel, uno de los dos valores del primer nivel todavía produce cuatro raíces simples, puesto que el otro es el único valor crítico del segundo nivel. Si la hay en el tercero, solo una de las cuatro entradas de ese nivel puede ser el valor crítico, y quedan seis raíces simples. En cualquier caso hay al menos cuatro raíces simples de $Q_n-\gamma$, todas con multiplicidad impar en $F_n\circ Q_n$.

Después de eliminar denominadores por un factor $T$ con $\log T=o(n)$, factorizamos en $\mathbb Z[X]$
$$
 T F_n(Q_n(X))=c_0 A(X) B(X)^2,
$$
con $c_0$ entero no nulo y $A$ primitivo sin raíces múltiples. El grado de $A$ está entre 4 y $8k$. El logaritmo de la altura de todos los factores y el de $|c_0|$ es $o(n)$. Basta usar la cota de Cauchy para los módulos de las raíces del producto y que el coeficiente principal de cada factor entero divide al del producto. Evaluando en $x=a_{n-3}$, $\operatorname{sf}(A(x))$ divide a $|c_0|T\operatorname{sf}(F_n(a_n))$ por paridad de las valoraciones. Se aplica (3) a $A(x)=\pm\operatorname{sf}(A(x))y^2$ y se obtiene (7).

En las formas excepcionales el escalar $c$ puede elegirse igual al coeficiente principal de $F_n$ al hacer mónico $V$. En la segunda forma usamos
$$
 a_n-\beta=(a_{n-1}-d_{n-1}/2)^2/d_{n-1}.
$$
Los primos de valoración impar del resultado entero solo pueden venir del escalar o del numerador o denominador de $d_{n-1}$, de tamaño $\exp(o(n))$. Esto concluye la clasificación.

## 7. Alcance

La independencia de clases cuadráticas que se obtiene en esta nota no obliga a que $C_{n+1}=C_n$. La cota es compatible con que cada $a_n$ tenga un primo enorme de exponente impar. Tampoco se sabe deducir de la sola convergencia de $a_{n+1}/a_n^2$ que los factores nuevos de $a_n-1$ deban faltar infinitas veces.
