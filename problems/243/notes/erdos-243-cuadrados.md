# Tramos de ascenso con una misma parte libre de cuadrados

Nota de investigación sobre el [problema 243 de Erdős](https://erdosproblemaday.com/problem/243). Resultado necesario para un contraejemplo, sin ninguna hipótesis adicional de velocidad. Pendiente de revisión independiente.

## Teorema

Sean $C_j,D_j,a_j$ enteros positivos con
$$
 C_{j+1}=a_j C_j-D_j,\qquad D_{j+1}=a_j D_j. \tag{1}
$$
Escribamos $h_j=C_{j+1}-C_j$. Existe una constante absoluta $c>0$ con la siguiente propiedad. En cualquier intervalo $[s,t]$ de ganancia $L=C_t-C_s$ suficientemente grande existen índices $s\le u<w\le t$ y un entero positivo $d$ libre de cuadrados tales que
$$
 \boxed{\quad C_w-C_u\ge c\frac{\log L}{(\log\log L)^2},
 \qquad h_i=d b_i^2\quad(u\le i<w),\quad b_i\in\mathbb Z_{>0}.\quad} \tag{2}
$$
Los índices del tramo son consecutivos. Los saltos fuera del tramo pueden tener cualquier signo y tamaño. También se permiten simplificaciones en las fracciones $C_j/D_j$.

Si $H=\max_{s\le i<t}(h_i)_+$, el tramo tiene al menos $c\log L/(H(\log\log L)^2)$ saltos. En particular, si $H=o(\log L/(\log\log L)^2)$ el número de saltos consecutivos de la misma clase cuadrática tiende a infinito. Una sola subida grande puede satisfacer (2), circunstancia importante para el alcance del teorema.

## 1. La congruencia que se impone en cada altura

Para cada $j$ con vecinos, de (1) se deduce
$$
 D_{j-1}^2\equiv C_{j-1} D_j\equiv h_{j-1}h_j\pmod {C_j}. \tag{3}
$$
En efecto, $D_{j-1}\equiv a_{j-1}C_{j-1}$, $C_{j-1}\equiv-h_{j-1}$ y $D_j\equiv-h_j$ módulo $C_j$. Esta congruencia de las colas se usa también en [la criba de DotCSV](https://erdosproblemaday.com/submission/vn8hxe). Aquí se van a preparar bloques de alturas que sirvan simultáneamente para todas las parejas de saltos cortos con producto distinto de un cuadrado. No se elige previamente el valor de los saltos ni la forma de la trayectoria.

## 2. Módulos simultáneos de tamaño controlado

**Lema.** Para todo $B$ entero suficientemente grande existen enteros impares $m_1,\ldots,m_B$, coprimos dos a dos, de producto $M$ con
$$
 \log M\le A B(\log B)^2 \tag{4}
$$
para una constante absoluta $A$. Para cada $m_i$ se cumple lo siguiente. Si $0<|b|\le B^2$ y $b$ es un cuadrado módulo $m_i$, entonces $b$ es un cuadrado en $\mathbb Z$.

Damos los detalles de la construcción para justificar en particular la uniformidad al crecer $B$. Para $z=B^4$, sea $\mathcal R$ el conjunto de los enteros $1\le n\le X=z^K$ que no tienen ningún factor primo $\le z$, con $K$ una constante entera absoluta que se elegirá grande. Para cada $b$ del rango anterior que no sea un cuadrado, la función $\chi_b(n)=(b/n)$ para $n$ impar y cero para $n$ par es un carácter de Dirichlet no principal de módulo $8|b|$, por reciprocidad cuadrática. Aquí $(b/n)$ denota el símbolo de Jacobi. En concreto, un primo impar con exponente impar en $|b|$ permite cambiar el signo variando una sola clase por el teorema chino del resto. En ausencia de ese primo, la clase cuadrática es una de $-1,2,-2$, con signo variable módulo 8. Para $n\in\mathcal R$ el carácter vale $1$ o $-1$.

Probaremos uniformemente
$$
 |\mathcal R|\gg X(\log z)^{-A_0},\qquad
 \#\{n\in\mathcal R:\chi_b(n)=-1\}\ge |\mathcal R|/4 \tag{5}
$$
con una constante absoluta $A_0$. Se incluye una criba elemental para que el argumento no dependa de la distribución de los primos en progresiones de módulo creciente.

Agrupamos los primos $\le z$ en bloques
$$
 \mathcal P_j=\{p:z^{2^{-j-1}}<p\le z^{2^{-j}}\},\qquad j=0,1,\ldots
$$
hasta que la cota superior sea menor que 2. Hay $O(1+\log\log z)$ bloques. En cada uno, $\sum_{p\in\mathcal P_j}1/p\le C$ con $C$ absoluto. Por ejemplo, la cota elemental $\pi(y)\ll y/\log y$ y la suma parcial entre $\sqrt y$ e $y$ lo dan para $y\ge4$. La cota elemental se obtiene contando primos en $(m,2m]$ mediante $\binom{2m}{m}\le4^m$ y sumando por intervalos diádicos. Luego $V_j=\prod_{p\in\mathcal P_j}(1-1/p)\ge e^{-2C}$ y $V=\prod_j V_j\gg (\log z)^{-A_0}$.

Sea $I_j(n)$ el indicador de que ningún primo del bloque divide a $n$. Denotemos por $E_{j,k}(n)$ la suma de los indicadores de divisibilidad por los productos de $k$ primos distintos del bloque, incluyendo $E_{j,0}=1$. Para un entero $r$ grande fijo, pongamos $R_j=2(r+j)$ y
$$
 U_j=\sum_{k=0}^{R_j}(-1)^k E_{j,k},\qquad T_j=E_{j,R_j+1}.
$$
Por las desigualdades de Bonferroni, $0\le I_j\le U_j$ y $U_j-I_j\le T_j$. En consecuencia
$$
 \prod_j U_j-\sum_j T_j\prod_{k\ne j}U_k
 \ \le\ \prod_j I_j\ \le\ \prod_j U_j. \tag{6}
$$

En cada producto de la expansión, cada divisor $d$ aparece una sola vez, con coeficiente de módulo 1, por la separación en bloques. Todos esos divisores cumplen
$$
 d\le z^{A_1},\qquad A_1=\sum_{j\ge0}(R_j+1)2^{-j}<\infty.
$$
Para cualquiera de los pesos no negativos $W=1$ y $W=1-\chi_b$, la suma de $W(n)$ sobre $n\le X$ divisibles por $d$ vale $X/d+O(1+8|b|)$. En el segundo caso se usa que $\chi_b(d m)=\chi_b(d)\chi_b(m)$ y la suma del carácter en un período completo es cero. Así, al promediar cada miembro de (6) con cualquiera de los pesos y dividir por $X$, se puede reemplazar cada indicador de divisibilidad por $1/d$, con error total $O((1+\log\log z)z^{A_1+2}/X)=o(V)$ tomando, por ejemplo, $K>A_1+4$.

Bajo ese reemplazo, los productos entre bloques se factorizan. Denotando los valores sustituidos con un asterisco, las mismas desigualdades de Bonferroni para sucesos independientes con probabilidades $1/p$ dan
$$
 V_j\le U_j^*\le V_j+T_j^*,\qquad
 T_j^*\le C^{R_j+1}/(R_j+1)!.
$$
Elegimos $r$ una vez para que $\sum_j T_j^*/V_j<1/20$, posible por la cota factorial. Entonces $V\le\prod U_j^*\le e^{1/20} V$, y la suma que se resta en (6) es a lo sumo $(\prod U_j^*)/20$. Por tanto ambos promedios ponderados de $\prod I_j$ están entre $0.9V$ y $1.1V$ para $B$ grande. El cociente entre el segundo y el primero es al menos $1/2$, y $1-\chi_b$ vale 2 exactamente cuando $\chi_b=-1$ dentro de $\mathcal R$. Esto prueba (5).

Tomamos para cada $i$ un grupo de $k=\lceil20\log B\rceil$ muestras uniformes independientes de $\mathcal R$, con reposición, independientes también entre grupos. Por (5), la probabilidad de que algún grupo no detecte algún $b$ no cuadrado del rango es a lo sumo $2B^3(3/4)^k=o(1)$. Un valor $-1$ del símbolo de Jacobi es suficiente para excluir una raíz cuadrada módulo el entero de la muestra.

Además, la probabilidad de que dos muestras dadas compartan un primo es a lo sumo
$$
 \sum_{p>z}\left(\frac{\lfloor X/p\rfloor}{|\mathcal R|}\right)^2
 \ll (\log z)^{2A_0}/z.
$$
Incluso sumando sobre $O(B^2(\log B)^2)$ pares el resultado tiende a cero. Hay una elección simultánea en la que no falla ninguna prueba y todas las muestras son coprimas dos a dos. Tomando $m_i$ igual al producto del grupo $i$ se concluye el lema, ya que $\log M\le B k\log X\ll B(\log B)^2$.

## 3. Extraer un tramo sin controlar descensos

Elijamos $B=\lfloor c_0\log L/(\log\log L)^2\rfloor$ con $c_0>0$ absoluto tan pequeño que (4) dé $M\le\sqrt L$. Por el teorema chino del resto existen bloques $Z+1,\ldots,Z+B$ con $m_i\mid Z+i$, repetidos con período $M$. Elegimos uno con $C_s\le Z$ y $Z+B<C_t$.

Si algún salto positivo es de tamaño al menos $B/4$, ese solo salto sirve en (2). Supongamos lo contrario. Sea $b$ la primera posición del intervalo con $C_b>Z+B$ y $a$ la última posición anterior con $C_a\le Z$. Todas las alturas de $a+1$ a $b-1$ pertenecen al bloque. Los saltos primero y último son positivos y el resto tienen módulo a lo sumo $B$, por estar ambos extremos en el bloque. Incluso un posible salto nulo se puede tratar sin hipótesis de redondeo en (1), como se explica a continuación.

Si $h_j=0$, entonces $C_j\mid D_j$ y $C_{j+1}=C_j$. A partir de ahí tanto los numeradores como los denominadores siguen siendo múltiplos de $C_j$. Para cualquier $j$ interior de este tramo, $C_j\ge Z+1$. En la elección del bloque podemos exigir $Z>L/4$, porque $M\le\sqrt L$ y podemos escogerlo en el tercio central entre $C_s$ y $C_t$. Un salto nulo dentro del tramo exigiría por tanto que el salto positivo de salida fuese al menos $C_j>B/4$. Es imposible.

Por (3) y el lema, $h_{j-1}h_j$ es un cuadrado entero en cada posición $a<j<b$. Al ser los saltos no nulos, todos tienen el mismo signo y la misma parte libre de cuadrados en valor absoluto. El primero es positivo, y el ascenso total entre $a$ y $b$ excede $B$. Esto da (2).

## 4. Aplicación a la serie

Para la serie de la pregunta, si la suma es racional de denominador $q$, se toman las [colas enteras de Koizumi](https://arxiv.org/abs/2504.05933)
$$
 D_j=q\prod_{i<j}a_i,\qquad C_j=D_j\sum_{i\ge j}1/a_i.
$$
Satisfacen (1). Como $G_r=\gcd(C_r,D_r)$ divide ambos estados desde el índice $r$, también puede aplicarse el teorema a $C_j/G_r,D_j/G_r$ en cualquier intervalo posterior. Todos los saltos del tramo extraído se multiplican por el mismo factor al volver a los estados originales, por lo que conservan una parte libre de cuadrados común.

Es posible expresarlo a partir de los $a_j$. Para
$$
 U_j=\frac{a_1\prod_{i<j}a_i}{a_j},\qquad V_j=U_{j+1}-U_j
$$
se tiene $U_j=\exp(o(j))$, por ser producto de los cocientes $a_i^2/a_{i+1}\to1$. La cola de la serie vale $1/a_j+O(1/a_j^2)$ y $a_j$ crece al menos geométricamente. Por tanto $h_j=(q/a_1)V_j+o(1)$, así que los $h_j$ son los enteros más próximos a $(q/a_1)V_j$ desde cierto índice.

Si la recurrencia pedida no se cumple finalmente, $C_j\to\infty$. En efecto, $h_j/C_j\to0$ por el mismo cálculo. Si $C_j$ está acotado en una subsucesión, en uno de esos índices tardíos $h_j=0$. Entonces $C_j\mid D_j$, y $C_{j+2}$ es un múltiplo positivo de $C_{j+1}=C_j$ con cociente menor que $3/2$, luego es el mismo valor. Se propaga la igualdad y (1) da la recurrencia de Sylvester. Así, en el caso pendiente, hay intervalos de ganancia arbitrariamente grande en cada cola, y (2) vale en todos ellos.

Esta condición no fuerza por sí sola el salto nulo. Por ejemplo, si las subidas son de orden $\sqrt{C_j}$, un salto individual puede superar el umbral logarítmico de (2).
