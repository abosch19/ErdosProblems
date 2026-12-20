# Dos criterios de irracionalidad para el problema 243 de Erdős

**Resultado parcial.** Esta nota no resuelve la [conjetura general](https://erdosproblemaday.com/problem/243). Es una propuesta de demostración sin revisión independiente. El punto adicional respecto a [la nota de DotCSV sobre una cota unilateral](https://erdosproblemaday.com/submission/vn8hxe) es aprovechar varias posiciones **dentro** de un tramo de incrementos iguales. La hipótesis de control por ambos lados permite trabajar en un intervalo estrecho.

Sean $a_n$ enteros positivos estrictamente crecientes y $r_n=a_n^2/a_{n+1}$. En cada uno de los dos casos siguientes, la serie $\sum_n 1/a_n$ es irracional.

* **A.** Para constantes $0<c<2$ y $B>0$, desde cierto índice se cumple
  $$
  1+\frac1n-\frac{B}{n\log n}\le r_n\le
  1+\frac1n+\frac{c}{n\log n}.
  $$
* **B.** Para constantes $c\ge2$ y $s>c-1$ se cumple
  $$
  r_n=1+\frac1n+\frac{c}{n\log n}
                 +O\!\left(\frac1{n(\log n)^s}\right).
  $$

Por ejemplo, B admite $c=2$ con cualquier $s>1$. Las condiciones no son vacías. Para $c>0$ se puede comenzar con $a_3$ suficientemente grande y redondear hacia arriba $a_n^2/(1+1/n+c/(n\log n))$ para obtener $a_{n+1}$. El error en $r_n$ es $O(a_n^{-2})$.

## 1. Numeradores enteros y divisores persistentes

Supongamos que la suma vale $p/q$, con $q>0$. Usamos los estados de [Koizumi](https://arxiv.org/abs/2504.05933) y [Cook](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf). Sean
$$
 D_n=q\prod_{i<n}a_i,\qquad C_n=D_n\sum_{i\ge n}\frac1{a_i},
 \qquad h_n=C_{n+1}-C_n,\qquad M_n=C_n/n.
$$
Al restar la suma parcial se ve que $C_n$ es entero positivo. Directamente,
$$
 C_{n+1}=a_nC_n-D_n,\qquad D_{n+1}=a_nD_n,\qquad
 D_n(D_n+C_{n+1})=C_nD_{n+1}. \tag{1}
$$
Finalmente $a_{n+1}\ge a_n^2/2\ge 2a_n$, así que la cola a partir de $n+1$ es $O(a_n^{-2})$. Por ello
$$
 C_n=\frac{D_n}{a_n}(1+O(a_n^{-1})),\qquad
 \frac{C_{n+1}}{C_n}=r_n+O(a_n^{-1}). \tag{2}
$$

En ambos casos $h_n>0$ para $n$ grande y $M_n\ll(\log n)^c$. En A, sumamos
$\log(M_{n+1}/M_n)\le c/(n\log n)+O(n^{-2}+a_n^{-1})$.
En B, al restar $c/(n\log n)$ queda un error absolutamente sumable, luego $M_n\sim K(\log n)^c$ con $K>0$.

En A también necesitamos que $M_n$ no esté acotado. Si lo estuviera, $1\le h_n\le J$ para algún entero $J$ desde cierto índice, por (2). Los $\gcd(C_n,D_n)$ forman una cadena creciente en divisibilidad por (1) y dividen a $h_n$. Tras estabilizarse, dividimos ambos estados por su máximo común divisor fijo. Los nuevos estados $u_n,v_n$ siguen satisfaciendo (1) y son coprimos. Cada $a_n$ posterior es coprimo con $v_n$ porque un primo común dividiría los dos estados siguientes. Por tanto hay $J$ primos distintos que dividen todos los $v_n$ suficientemente tardíos. El teorema chino del resto da un bloque de $J$ enteros consecutivos, por encima del valor actual de $u_n$, cada uno divisible por uno de esos primos. La sucesión $u_n$ crece sin cota, con saltos a lo sumo $J$, y no puede pisar ni saltar ese bloque. Es una contradicción.

Usaremos la siguiente observación de la [nota sobre la cota unilateral, §1](https://erdosproblemaday.com/submission/vn8hxe). Para todo $\eta>0$ pequeño existen enteros libres de cuadrados $P$ arbitrariamente grandes tales que
$$
 Q=\max_{p\mid P,\ p\ {\rm primo}} p \le P^{1/2+\eta},
 \qquad P\mid D_n\quad(n>P^2). \tag{3}
$$
En efecto, sea $L_m=\operatorname{mcm}(q,a_1,\ldots,a_m)$. Como $L_m$ elimina los denominadores de la cola racional, $D_{m+1}/L_m$ divide a $C_{m+1}$. Este cociente se multiplica en cada paso por $\gcd(a_m,L_{m-1})$. Así, entre los primeros $m$ términos solo $O(\log m)$ carecen de un primo nuevo, pues salvo el posible término 1 cada uno de estos pasos al menos duplica el cociente, y $C_{m+1}\ll m(\log m)^c$. Elegimos un primo nuevo por cada paso que lo permite, descartamos los menores o iguales a $\sqrt m$ y ordenamos $p_1<\cdots<p_d$, con $d=m-o(m)$. Escribimos $S_i=\sum_{j\le i}\log p_j$. Se tiene $S_d=O(2^m)$ porque $a_{n+1}\le 2a_n^2$ finalmente. Si $\log p_i>(1/2+\eta)S_i$ para todo $i$, entonces $S_i>S_{i-1}/(1/2-\eta)$ para $i\ge2$, imposible para $m$ grande. El producto hasta el primer índice que falla cumple (3), pues excede $\sqrt m$.

## 2. Un intervalo donde cada tramo es corto

En A elijamos $\max(0,c-1)<b<c/2$. En B elijamos $\max(0,c-s)<b<1$. Así en ambos casos $b<\min(1,c/2)$. Fijamos
$$
 b<\beta<\min(1,c),\qquad \ell=\beta(1/2+\eta)<1/2
$$
tomando $\eta$ suficientemente pequeño. Para cada $P$ de (3) ponemos $T=P^{1/\beta}$ y elegimos $H$ de la forma $(j+1/2)P$ más próximo a $T^c$. Entonces $H\sim T^c$ y $Q\le T^\ell$.

En A sea $F_n=M_n$ y en B sea $F_n=M_n(1+c/\log n)$. Sea $N$ el primer índice, tras un umbral fijo grande, con $F_N\ge H$. Existe por la falta de cota. Como $F_n\ll(\log n)^c$, tenemos $\log N\gg T$. Por (2),
$|F_{n+1}-F_n|\ll F_n/n$, así que $F_N=H+O(H/N)$.
Fijemos $J_0>c+1$. En el intervalo
$$
 I=[N,N+\lfloor N/T^{J_0}\rfloor]
$$
la variación respecto a $H$ es $O(H/T^{J_0})$ por la misma estimación. En A, $h_n=F_n+O(M_n/\log n)$ y en B, $h_n=F_n+O(M_n/(\log n)^s)$. En particular,
$$
 |h_n-H|\ll T^b,\qquad C_n\le 4NH\qquad(n\in I). \tag{4}
$$
El intervalo de valores permitido para $h_n$ no contiene ningún múltiplo de $P$ y tiene longitud $o(\sqrt H)$.

Un tramo de $Q$ saltos iguales a $v$ dentro de $I$ es imposible. Si un primo $p\mid P$ no divide a $v$, alguna de las primeras $p$ alturas $C_j$ del tramo es cero módulo $p$. Como $p\mid D_j$, (1) impone $p\mid C_{j+1}$, contradicción. Luego $P\mid v$, lo que contradice (4). Además, dos saltos distintos $u,v$ de (4) nunca tienen producto cuadrado para $T$ grande. De tenerlo serían $d x^2,d y^2$ con $d\ge1$ entero y $x,y$ enteros positivos distintos. Su distancia sería al menos $\sqrt d(\sqrt u+\sqrt v)$.

## 3. Estimación de criba

Detallamos la herramienta de la [nota citada, §2](https://erdosproblemaday.com/submission/vn8hxe) en la forma que usaremos. Sea $X=4NH$. Para un número fijo de desplazamientos enteros distintos $s_i\ge0$, prohibimos que $B+s_i$ sea divisible por un primo de cierto conjunto de Frobenius de densidad $\delta_i$. Esto significa que se especifica una unión de clases de conjugación en un grupo de Galois, y $\delta_i$ es su proporción. Se pueden omitir los primos que dividan un entero positivo $W$. Suponemos que los campos son de descomposición de polinomios mónicos enteros de grado acotado y que coeficientes en valor absoluto, desplazamientos y $W$ son $T^{O(1)}$. Entonces el número de $1\le B\le X$ admisibles es a lo sumo
$$
 X T^{-\sum_i\delta_i+o(1)}. \tag{5}
$$
Las constantes de grado y tamaño se fijan antes de hacer crecer $T$.

En efecto, el compositum tiene grado acotado y discriminante absoluto $D\le T^{O(1)}$. Para verlo, una combinación lineal entera de todas las raíces con coeficientes acotados separa los encajes del campo, pues basta evitar un número acotado de hiperplanos en una cuadrícula. El discriminante del generador resultante está acotado por una potencia de $T$ usando la cota de las raíces. Al pasar al compositum las proporciones no cambian.

Fijado $0<\xi<1$, para $y\ge\exp(T^\xi)$ el número de primos de cada conjunto hasta $y$ es uniformemente $(\delta_i+o(1))\operatorname{Li}(y)$ por [Thorner y Zaman, teorema 1.1](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-s.pdf). En efecto, $\log D=O(\log T)$ y el grado es acotado. Un posible cero excepcional $\gamma$ satisface $1-\gamma\gg_\epsilon D^{-\epsilon}$ para todo $\epsilon>0$. Si $1-\gamma<1/(16\log D)$, [el teorema de Stark](https://gaati.org/zykin/zykin/2005_BS.pdf#page=4) lo reduce a un subcampo cuadrático y se aplica el teorema de Siegel para caracteres reales de conductor a lo sumo $D$. En el otro caso basta la cota explícita. Elegir $\epsilon$ pequeño hace despreciable el término excepcional. Para el campo trivial basta el teorema de los números primos.

Sea $r=2\lceil(\log T)^2\rceil$ y $z=\exp(\kappa T/r)$ con $\kappa>0$ fijo tan pequeño que $z^r\le X^{1/4}$. Usamos solo los primos entre $\exp(T^\xi)$ y $z$. En este rango no dividen a $W$, al discriminante ni a las diferencias de desplazamientos para $T$ grande. Si $g(p)$ cuenta las clases prohibidas módulo $p$, la suma parcial de los recíprocos de esos primos con multiplicidades da
$$
 \sum g(p)/p=((1-\xi)\textstyle\sum_i\delta_i+o(1))\log T.
$$
Por Bonferroni truncamos la inclusión-exclusión en el orden par $r$. El error de redondeo por el teorema chino del resto es a lo sumo $(1+O(z))^r\le X^{1/3}$. El error al completar el producto principal, dividido por $X$, es a lo sumo $\sum_{j>r}(O(\log T))^j/j!$, menor que cualquier potencia inversa fija de $T$. Aplicamos $\prod(1-g(p)/p)\le\exp(-\sum g(p)/p)$ y hacemos $\xi$ arbitrariamente pequeño. Esto prueba (5).

## 4. La primera posición de un tramo

Fijemos una profundidad $R$. Cuando $h_j=v$ y conocemos los $R$ saltos anteriores, escribimos $S_0=0$ y $S_t=\sum_{i=1}^t h_{j-i}$. Si $p\mid C_j$, la identidad (1) implica, módulo $p$,
$$
 x_0=v,\qquad x_t(x_t+S_{t-1})=S_t x_{t-1},
 \qquad x_t=-D_{j-t}. \tag{6}
$$
En particular, en un cambio de $u$ a $v$ necesitamos que $uv$ sea cuadrado módulo $p$. Por (4) no lo es en $\mathbb Q$. Podemos por tanto descartar una proporción $1/2$ de primos por (5) en el campo cuadrático asociado.

Recogemos el argumento del árbol de [DotCSV, §3](https://erdosproblemaday.com/submission/vn8hxe) para precisar la uniformidad. Con los saltos anteriores fijos, salvo $T^{o(1)}$ valores de $v$ en (4), podemos descartar en su lugar una proporción
$$
 \alpha_R=1-q_R,\qquad q_0=1,\qquad q_{i+1}=q_i-q_i^2/2. \tag{7}
$$
En particular $\alpha_R\to1$.

En efecto, sea $g_t(X)=X(X+S_{t-1})/S_t$. Los polinomios mónicos de los niveles del árbol inverso son
$$
 f_0(X)=X-v,\qquad f_t(X)=S_t^{2^{t-1}} f_{t-1}(g_t(X)).
$$
Tienen coeficientes enteros de tamaño $T^{O_R(1)}$. Los productos de discriminantes de los pares de hijos de cada nivel son
$$
 A_t(v)=(-4S_t)^{2^{t-1}}f_{t-1}(-S_{t-1}^2/(4S_t)).
$$
Son formas afines enteras no constantes en $v$. Sus ceros son distintos y a distancia $\asymp_R H$ del intervalo (4). Para comprobarlo dividimos las variables y los saltos por $H$. En el límite los mapas son $G_t(X)=X(X+t-1)/t$ y los valores críticos $w_t=-(t-1)^2/(4t)$. Los ceros normalizados tienden a $G_1\circ\cdots\circ G_{t-1}(w_t)$. El primero es cero, el segundo $1/64$ y los siguientes son positivos estrictamente decrecientes. Para $j\ge2$, $w_{j+1}$ está entre $-(j-1)/2$ y cero, y $G_j$ es creciente en $[w_{j+1},0]$ con imagen contenida en $(w_j,0]$. El último mapa $G_1$ invierte el orden sobre los números negativos. La afirmación sigue por continuidad. En particular no hay raíces múltiples.

Si las clases de los $A_t$ son independientes en $\mathbb Q^\times/\mathbb Q^{\times2}$, el grupo de Galois es todo el grupo del árbol binario. Para justificar la inducción, el grupo completo de profundidad $t-1$ tiene exactamente $t-1$ caracteres cuadráticos independientes. En cada nivel nuevo, un carácter restringido al grupo de intercambios de hermanos debe ser invariante por permutación transitiva de sus coordenadas, por lo que solo se añade el signo total de ese nivel. Las raíces cuadradas de los productos $A_i$ anteriores están en el campo anterior por las diferencias de hermanos y realizan todos esos caracteres. Por independencia, $\sqrt{A_t}$ no está en ese campo. El núcleo que actúa en el nivel $t$ contiene por tanto un vector de intercambios de peso impar. Es un subespacio binario invariante bajo el grupo anterior. Si fuera propio, su ortogonal tendría un número impar de vectores no nulos, y alguno sería fijo porque el grupo es de orden potencia de dos. Por transitividad tal vector tendría todas sus entradas iguales a uno, imposible por el peso impar. Esto prueba la inducción. Un automorfismo uniforme fija alguna hoja solo si no intercambia las dos ramas iniciales y al menos una rama tiene una hoja fija. Esto da (7). La ausencia de hojas fijas prohíbe una raíz de $f_R$ módulo $p$, fuera de los primos que dividen su discriminante o los $S_t$.

Para contar las excepciones, supongamos que un producto no vacío de las formas es un cuadrado. Tras extraer contenidos, elijamos un factor primitivo $av+d$. Su parte libre de cuadrados con signo $m$ divide, en valor absoluto, el producto de los contenidos y los determinantes por pares de las formas primitivas. En efecto, cada primo de valoración impar debe dividir un contenido u otro factor. Los determinantes son no nulos y el producto es $T^{O_R(1)}$. La cota elemental del número de divisores da $T^{o(1)}$ opciones para $m$. En $av+d=mz^2$, $z\ge0$, tenemos $\gcd(a,mz)=1$. Las raíces cuadradas de una unidad módulo $|a|$ ocupan a lo sumo $T^{o(1)}$ clases, por el teorema chino del resto y las cotas de dos raíces para potencias de primos impares y cuatro para potencias de dos. Como $|av+d|\asymp_R |a|H$, el intervalo para $z$ tiene longitud $O_R(T^b\sqrt{|a|/(|m|H)})$. Por clase hay $O_R(1+T^b/\sqrt H)=O_R(1)$ opciones. Esto prueba la estimación de excepciones.

## 5. Posiciones adicionales dentro del tramo

Supongamos que el salto $u$ va seguido de al menos $t$ saltos $v$ iguales, con $u\ne v$ y $2\le t\le L$ para un entero fijo $L$. Aplicamos (6) **en la posición del salto número $t$ de ese tramo**. Ahora $S_i=iv$ para $i<t$ y $S_t=(t-1)v+u$.

Mientras $x_{i-1}=v$, las dos opciones para $x_i$ con $i<t$ son $v$ y $-iv$. Si tomamos $-iv$ con $1\le i\le t-2$, el discriminante del paso siguiente es
$$
 -i(3i+4)v^2.
$$
Si todos esos discriminantes son no cuadrados módulo $p$, solo es posible llegar al penúltimo nivel con $x_{t-1}=v$ o $x_{t-1}=-(t-1)v$. Los respectivos discriminantes finales son
$$
 D_+=v[(t-1)(t+3)v+4u],\qquad
 D_-=-(t-1)v[3(t-1)v+4u]. \tag{8}
$$
Si ambos son también no cuadrados módulo $p$, no existe camino completo. Omitimos siempre los primos que dividen a 2 o a los factores usados.

Con $u$ fijo, salvo $T^{o(1)}$ valores de $v$, las clases de $D_+,D_-$ son independientes módulo el subgrupo generado por los $-i(3i+4)$ para $1\le i\le t-2$. En efecto, una dependencia incluiría al menos uno de los dos factores lineales entre corchetes de (8), cada uno presente una sola vez. Estos tienen ceros negativos distintos, diferentes del cero de $v$, y a distancia $\asymp_t H$ de la banda. Se aplica al factor elegido el mismo recuento del final del §4, incluyendo las constantes en el producto de contenidos. La unión para $2\le t\le L$ conserva la cota $T^{o(1)}$.

Fuera de esas excepciones, en la extensión generada por las raíces cuadradas correspondientes, una proporción al menos $2^{-(t-2)}$ de los automorfismos cambia el signo de las raíces de todas las constantes negativas. Es una condición compatible por conjugación compleja, y hay a lo sumo $t-2$ condiciones binarias. Por independencia, una cuarta parte de ellos cambia también los signos de ambas raíces de (8). Descartamos así una proporción **al menos $2^{-t}$** de los primos en la posición $t$. No se pide independencia entre posiciones, ya que corresponden a desplazamientos diferentes en (5).

## 6. Recuento final

Elegimos $R,L$ tan grandes que
$$
 \alpha_R>b,\qquad \alpha_R+\sum_{t=2}^L2^{-t}> b+\ell .
$$
Es posible porque $b<1$ y $\ell<1/2$. Llamaremos excepcional a un valor de un nuevo tramo si cae en cualquiera de las excepciones de los §§4 y 5, dados los saltos anteriores. Fijaremos después un entero $k$.

Para cada inicio $n$ en la primera mitad de $I$, describimos los primeros $R+k$ tramos de saltos constantes desde $n$, por sus valores y longitudes. El primero puede estar truncado a la izquierda. Caben todos, pues cada longitud es menor que $Q$ y $(R+k)Q=o(|I|)$. Hay $\gg N/T^{J_0}$ alturas iniciales distintas $C_n$ por positividad de los saltos. Los primeros $R$ tramos admiten $O(T^{R(b+\ell)})$ descripciones. Para los siguientes ya conocemos al menos $R$ saltos previos.

Para cada descripción fijada, las alturas examinadas son $C_n+s_i$ con desplazamientos distintos, sumas de saltos positivos de tamaño total $T^{O(1)}$. Los polinomios y los productos de primos omitidos satisfacen las cotas de (5), pues $R,L,k$ son fijos. En cada tramo posterior a los primeros $R$ se aplica uno de estos tres recuentos.

| Tipo de tramo | Exponente máximo del número de opciones dadas las anteriores | Exponente mínimo que se resta por (5) |
|---|---:|---:|
| Excepcional, cualquier longitud | $\ell+o(1)$ | $1/2$ |
| Ordinario, longitud menor que $L$ | $b+o(1)$ | $\alpha_R$ |
| Ordinario, longitud al menos $L$ | $b+\ell+o(1)$ | $\alpha_R+\sum_{t=2}^L 2^{-t}$ |

En la primera fila usamos solo el producto no cuadrado $uv$ en el cambio. En la última se aplican además las pruebas de las posiciones $2,\ldots,L$. El número de patrones de filas es acotado para $k$ fijo. Si $\delta>0$ es la menor diferencia entre la tercera y la segunda columna sin los términos $o(1)$, la suma de (5) sobre todas las descripciones da
$$
 \frac{N}{T^{J_0}}\ll X T^{R(b+\ell)-k\delta+o(1)}
 \ll N T^{c+R(b+\ell)-k\delta+o(1)}.
$$
Fijamos $k$ con $k\delta>J_0+c+R(b+\ell)$ y hacemos crecer $P$. La desigualdad es imposible. Esto termina la demostración de A y B.

## Qué queda pendiente

La mera condición $r_n\to1$ solo da $h_n=o(C_n)$. El argumento necesita reunir muchos saltos en una banda de longitud $o(\sqrt H)$ y, para que la criba domine el número de opciones, de longitud $O(T^b)$ con $b<1$. No se ha deducido esa concentración de la hipótesis original. En particular, el criterio A no elimina la cota inferior y B no cubre un error arbitrario $o(1/(n\log n))$ cuando $c=2$.
