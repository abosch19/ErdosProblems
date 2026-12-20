# Subseries arbitrarias y pesos variables en el problema 243

**Resultado parcial sin hipótesis de velocidad.** Esta nota desarrolla el método de la [nota sobre independencia](erdos-243-independencia.md). No presupone la respuesta a la [conjetura de Erdős](https://erdosproblemaday.com/problem/243) y no demuestra la recurrencia pedida. No tiene revisión independiente.

## 1. Particiones arbitrarias

Sean $a_1<a_2<\cdots$ enteros positivos tales que
$$
 \frac{a_{n+1}}{a_n^2}\longrightarrow1,\qquad
 S=\sum_{n\ge1}\frac1{a_n}\in\mathbb Q. \tag{1}
$$

**Teorema 1.** En cualquier partición de los índices en $r\ge2$ conjuntos infinitos, las sumas de **cualesquiera $r-1$ partes** son algebraicamente independientes sobre $\mathbb Q$. En particular, una subserie infinita cuyo complemento sea infinito tiene suma trascendente.

Más generalmente, sean $b_n\in\mathbb Q^s$ vectores tomados de un conjunto finito y
$$
 \alpha=\sum_{n\ge1}\frac{b_n}{a_n}.
$$
El grado de trascendencia de las coordenadas de $\alpha$ es exactamente la dimensión del espacio afín generado por los vectores que se repiten infinitas veces. Todas las relaciones algebraicas se deducen de las relaciones afines racionales forzadas por esos vectores y el prefijo finito.

No se necesita que las partes tengan densidad positiva ni que reaparezcan dentro de una distancia acotada.

**Ejemplo.** Existe una familia de cardinalidad continua de subseries cuyas sumas son algebraicamente independientes. Enumeremos por los índices naturales los pares $(m,E)$ donde $m\ge1$ y $E$ es un subconjunto cualquiera de las cadenas binarias de longitud $m$. A cada cadena binaria infinita le asignamos los índices en que su prefijo de longitud $m$ pertenece a $E$. Dadas $s$ cadenas distintas, para todo $m$ grande sus prefijos son distintos y se puede realizar cada uno de los $2^s$ vectores de pertenencia. La dimensión del espacio afín es $s$.

## 2. Un resultado escalar con pesos no acotados

Usamos la altura $h(a/b)=\log\max(|a|,b)$ en forma irreducible con $b>0$. Sea $H_n=\log a_n$.

**Teorema 2.** Si $b_n\in\mathbb Q$ y $h(b_n)=o(H_n)$, la suma $\sum b_n/a_n$ cumple exactamente una de las siguientes tres alternativas.

1. Los pesos son finalmente constantes y la suma es racional.
2. Hay infinitos cambios $b_n\ne b_{n-1}$ con distancias no acotadas entre cambios sucesivos. La suma es un número de Liouville.
3. Hay infinitos cambios con distancias acotadas entre cambios sucesivos. La suma es trascendente y para cada $l\ge1$ existe $M_l<\infty$ tal que, si $P\in\mathbb Z[X]$ es no nulo y $\deg P\le l$,
$$
 |P(\alpha)|\ge(2+\|P\|_\infty)^{-M_l}. \tag{2}
$$

Aquí $\|P\|_\infty$ es el máximo de los valores absolutos de sus coeficientes. El enunciado escalar no requiere que los pesos pertenezcan a un conjunto finito.

## 3. Una forma común de las sumas

Con $q$ un denominador de $S$, escribimos
$$
 x_n=\sum_{i\ge n}1/a_i=\frac{C_n}{D_n},\quad
 D_n=q\prod_{i<n}a_i,\quad d_n=\frac{C_{n+1}}{C_n},\quad t_n=\frac1{x_n}.
$$
Restar el prefijo muestra que $C_n$ es entero. Como en la [representación de las colas de Koizumi](https://arxiv.org/abs/2504.05933),
$$
 d_n=a_n-t_n\to1,\qquad
 t_{n+1}=f_n(t_n),\qquad f_n(T)=T+T^2/d_n. \tag{3}
$$
En efecto $d_n=a_n^2 x_{n+1}/(1+a_nx_{n+1})$ y por crecimiento $x_{n+1}\sim1/a_{n+1}$. Así $\log C_n=o(n)$, $h(d_n)=o(n)$ y $H_n\sim c2^n$ con $c>0$, pues $H_{n+1}=2H_n+o(1)$. En particular $\sum_{i<n} H_i=(1+o(1))H_n$, $x_n=\exp((-1+o(1))H_n)$ y $h(x_n)=(1+o(1))H_n$.

Por suma por partes,
$$
 \sum_{n\ge1}\frac{b_n}{a_n}
 = b_1 S + \sum_{n\ge2} u_n x_n,\qquad u_n=b_n-b_{n-1}. \tag{4}
$$
Las sumas convergen absolutamente si todas las coordenadas de los pesos tienen altura $o(H_n)$. Bajo esa hipótesis $h(u_n)=o(H_n)$, entendiendo las alturas de vectores como máximos. La altura de un prefijo $B_n=b_1 S+\sum_{2\le i<n}u_i x_i$ es a lo sumo $(1+o(1))H_n$. En efecto, los $D_i$ están anidados por divisibilidad, $\log D_{n-1}\le (1+o(1))H_n$ y los denominadores de los $u_i$ del prefijo tienen producto de logaritmo $o(H_n)$ por crecimiento geométrico. Las sumas están acotadas. Si los últimos $l_n$ pesos $u_i$ del prefijo son cero con $l_n\to\infty$, la altura del prefijo es $o(H_n)$.

## 4. Dos lemas de independencia

Las demostraciones se incluyen para precisar cómo se trabajan los pesos que cambian con el índice. El [argumento general de transferencia](erdos-243-independencia.md) usa un polinomio auxiliar como en el [método de Mahler](https://faverjon.perso.math.cnrs.fr/AdamczewskiFaverjon_Nishioka.pdf).

Pasamos a una subsucesión infinita. Para toda colección numerable de sucesiones racionales que necesitemos podemos refinarla de manera que cada polinomio racional en ellas sea finalmente cero o finalmente no nulo. Se enumeran los polinomios, se escoge un subconjunto infinito con una de las alternativas en cada paso y se toma una diagonal creciente. Las expresiones racionales en las sucesiones, identificadas por igualdad final y excluyendo denominadores nulos, forman entonces un cuerpo.

Escribimos $K$ para el subcuerpo generado por $d_{n+j},u_{n+j}$ para $j\ge0$ y, en su caso, otras sucesiones racionales de altura $o(H_n)$ mencionadas explícitamente. Todos sus elementos tienen esa misma cota, ya que cada expresión requiere un número fijo de operaciones. Las clases de $x_n$ y de los prefijos se incluyen en el cuerpo mayor. Usamos $z$ para la clase de $x_n$ y $Z$ para una indeterminada. Se tiene $z$ trascendente sobre $K$, pues en cualquier polinomio no nulo en $z$ el término de menor grado domina, al tener los coeficientes no nulos valores absolutos entre $e^{-o(H_n)}$ y $e^{o(H_n)}$.

Para un vector de pesos $v_n$ de altura $o(H_n)$ consideramos el desarrollo en $Z=1/T$ de
$$
 F_n(T)=\sum_{j\ge0}\frac{v_{n+j}}{f_{n+j-1}\circ\cdots\circ f_n(T)}. \tag{5}
$$
La composición vacía es la identidad. El término $j$ empieza en grado $2^j$. Cada coeficiente de grado fijo tiene altura $o(H_n)$. Incluimos los pesos usados en $K$. Así obtenemos una serie formal vectorial $\mathcal F$ con coeficientes en $K$.

La evaluación en $t_n$ de la serie truncada antes del grado fijo $L$ aproxima el valor real $F_n(t_n)$ con error $\le\exp((-L+o(1))H_n)$. Para los términos con $2^j<L$ se usa Taylor en un disco fijo pequeño, ya que $Z$ pasa a $d_i Z^2/(1+d_i Z)$, $1/2<d_i<2$ finalmente, y cada peso cuesta $e^{o(H_n)}$ para $j$ fijo. El resto de la suma está acotado por $\sum_{j:\,2^j\ge L}\exp((-1+o(1))H_{n+j})$ con el $o(1)$ uniforme a partir de $n$. El crecimiento de $H_{n+j}$ da la cota. Se puede usar directamente $H_{n+j}=(1+o(1))2^j H_n$ uniforme en $j\ge0$.

**Lema 1.** Si los vectores de clases $v^{(j)}$ de los $v_{n+j}$, para $j\ge J$, generan $K^s$ para **todo** $J$, las $s$ coordenadas de $\mathcal F$ son algebraicamente independientes sobre $K(T)$.

**Demostración.** Denotemos por $\mathcal F_k$ la serie formal que comienza en $n+k$, con su propia variable, y $f^{(k)}(T)=T+T^2/d^{(k)}$, donde $d^{(k)}$ es la clase de $d_{n+k}$. Se cumple
$$
 \mathcal F_k(T)=v^{(k)}/T+\mathcal F_{k+1}(f^{(k)}(T)).
$$
Por el argumento de [monomio mínimo, §4 de la nota de independencia](erdos-243-independencia.md), una dependencia implica la existencia de $c\in K^s$ no nulo y de $g_k\in K(T)$ con
$$
 g_k(T)-g_{k+1}(f^{(k)}(T))=\frac{c\cdot v^{(k)}}{T}. \tag{6}
$$
Recordamos la justificación. Se ordenan los monomios de las variables de la relación primero por grado total y luego lexicográficamente. La relación normalizada de monomio principal mínimo es única. Se transporta del paso siguiente al actual sustituyendo las variables por $W-v^{(k)}/T$ y el argumento por $f^{(k)}$. En el sentido inverso se descomponen los coeficientes en la base $1,T$ sobre $K(f^{(k)})$. Esos dos elementos siguen siendo independientes sobre las series de Laurent en $1/f^{(k)}$ por paridad de órdenes en infinito. De aquí que el monomio mínimo se conserve y las dos relaciones normalizadas coincidan tras la sustitución. Los coeficientes de grado total máximo son constantes en $T$, pues su grado racional se duplicaría al retroceder un paso, para cualquier número de pasos. Esos coeficientes no cambian con $k$. En grado total inmediatamente inferior, tomando una componente no nula del gradiente de la parte superior se obtiene (6), cambiando un signo si hace falta. Se usa característica cero.

Por (6), $2\deg g_{k+1}\le1+\deg g_k$, por lo que finalmente $\deg g_k\le1$. Si $g_{k+1}$ tiene un polo, sus preimágenes por $f^{(k)}$ han de ser polos de $g_k$ o de $1/T$. Una preimagen doble daría un polo doble imposible, también en infinito. Si hubiera dos preimágenes simples, una tendría que ser 0, por lo que el único polo de $g_{k+1}$ sería 0 y el de $g_k$ sería $-d^{(k)}\ne0$. Pero aplicado un paso antes el mismo argumento obliga a que el único polo de $g_k$, si existe, sea 0. Por tanto todos los $g_k$ son finalmente constantes. En (6) eso implica $c\cdot v^{(k)}=0$ para todo $k$ grande, contradictorio. $\square$

Llamamos despreciable a cualquier sucesión real de tamaño $O_L(e^{-L H_n})$ para cada $L>0$ fijo en la subsucesión elegida.

**Lema 2.** Supongamos la independencia formal del lema 1. Sean $B_n$ vectores racionales acotados de altura $O(H_n)$, con clases $B$ en el cuerpo mayor. Sea $A(Y,W)$ un polinomio con coeficientes en $K$, donde $Y$ tiene las coordenadas de $B$ y $W$ las de $\mathcal F$. Si
$$
 A_n(B_n,F_n(t_n))
$$
es despreciable, entonces $A(B,W)$ es idénticamente cero como polinomio en $W$.

**Demostración.** Supongamos $A(B,W)\ne0$. Elijamos una subfamilia maximal $Y_*$ de las coordenadas de $B$ algebraicamente independiente sobre $K(z)$ y sea $r$ su tamaño. Se toma la norma de $A(B,W)$ en la extensión finita $K(z,B)/K(z,Y_*)$. Al quitar denominadores se obtiene $Q(Z,Y,W)\in K[Z,Y,W]$ no nulo, con $r$ variables en $Y$, tal que $Q(z,Y_*,W)$ es múltiplo de $A(B,W)$. El factor multiplicador tiene coeficientes de altura $O(H_n)$ porque son expresiones racionales fijas en los generadores del cuerpo mayor utilizados en la norma. Por tanto, tras evaluar, $Q_n(x_n,Y_{*,n},F_n(t_n))$ es despreciable.

Por independencia formal,
$$
 Q(Z,Y,\mathcal F)=Z^e G(Z,Y),\qquad
 G\in K[[Z]][Y],\qquad G(0,Y)\ne0 .
$$
Al truncar en grado $L$ antes de evaluar, los cálculos anteriores dan
$$
 |[G]_{<L,n}(x_n,Y_{*,n})|\le\exp((-L+o(1))H_n)
$$
para cada $L$ fijo. Se usa el truncamiento de $\mathcal F$ antes de $L+e$ y se divide por $x_n^e$.

Elijamos $C$ entero con $h(x_n)+\sum h(Y_{*,n,i})\le C H_n$. Para $d$ grande fijo y $L=(C+1)d$ hay un polinomio no nulo $R(Z,Y)$ de grados a lo sumo $d$ por separado en $Z$ y en el conjunto $Y$, múltiplo de $G$ módulo $Z^L$. En el espacio de grado en $Y$ a lo sumo $d$ sobre $K[Z]/(Z^L)$, la multiplicación por $G$ desde grado a lo sumo $d-g$, $g=\deg_Y G$, es inyectiva al mirar el primer coeficiente no nulo en $Z$. La codimensión de la imagen sobre $K$ es
$$
 L\left(\binom{d+r}r-\binom{d-g+r}r\right).
$$
Vale $O(d^r)$ si $r\ge1$ y cero si $r=0$, mientras que los candidatos a $R$ forman un espacio de dimensión $(d+1)\binom{d+r}r$. Así existe $R$. Su valor racional en $x_n,Y_{*,n}$ es no nulo finalmente por independencia de estas clases. El denominador tiene logaritmo $\le(Cd+o(1))H_n$ por la cota de grados y la altura de los coeficientes. Sin embargo, la divisibilidad por $G$ módulo $Z^L$ acota el valor absoluto por $\exp((-L+o(1))H_n)$, contradicción. $\square$

## 5. Demostración del teorema 1

Demostramos una versión que también se usará con otros pesos. En
$$
 \alpha=b+\sum_{n\ge1}u_n x_n\in\mathbb R^s,\qquad b\in\mathbb Q^s,
$$
supongamos que los $u_n\in\mathbb Q^s$ tienen altura $o(H_n)$ y que los no nulos pertenecen a una lista **finita de rectas racionales por el origen**. El grado de trascendencia es la dimensión del espacio vectorial generado por las rectas utilizadas infinitas veces. Proyectando sobre una base de ese espacio y absorbiendo los términos excepcionales en $b$ podemos suponer que la dimensión es $s>0$.

Supongamos que $P(\alpha)=0$ con $P$ racional no nulo de grado mínimo. El subespacio racional
$$
 L=\{v\in\mathbb Q^s:\ D_vP=0\text{ como polinomio}\}
$$
es propio por ser $P$ no constante. Por un cambio racional invertible de variables podemos suponer que $L$ es un espacio de coordenadas. El polinomio no contiene esas variables y podemos suprimirlas, proyectando los $u_n$. La finitud de la lista de rectas se conserva. Los vectores frecuentes siguen generando el espacio proyectado, que tiene dimensión positiva. El polinomio en este espacio es todavía de grado mínimo para el nuevo punto. De ahora en adelante se tiene así
$$
 D_vP(\alpha)\ne0\quad\text{para cada vector racional }v\ne0. \tag{7}
$$
De hecho la derivada es un polinomio no nulo de grado menor.

**Caso con direcciones que reaparecen a distancias fijas.** Si los huecos entre los $u_n$ no nulos son acotados, partimos de cualquier subsucesión de posiciones no nulas. Si son no acotados, tomamos posiciones no nulas $n$ precedidas por un número de ceros que tiende a infinito. Pasamos a una diagonal de modo que en cada desplazamiento fijo $j\ge0$ el vector $u_{n+j}$ sea finalmente cero, o bien sea finalmente no nulo y pertenezca a una recta fija de la lista. Esta elección solo usa que la lista es finita.

Consideremos la sucesión de símbolos resultante en $j$. Supongamos primero que tiene infinitos símbolos no nulos, lo que necesariamente ocurre en el caso de huecos acotados. Sea $V$ el espacio generado por las rectas que aparecen infinitas veces en esa sucesión. Tomando un desplazamiento fijo $J$ y comenzando de nuevo en $n+J$, todos los símbolos son cero o pertenecen a $V$. La escala $H_{n+J}$ es comparable con $H_n$ por ser $J$ fijo. Escribamos $n$ de nuevo para el inicio desplazado.

Sea $A$ una matriz cuyas columnas den una base racional de $V$ y $B$ una inversa por la izquierda racional. Tomemos $v_i=B u_i$. Para cada desplazamiento fijo $j\ge0$, se cumple $u_{n+j}=A v_{n+j}$ finalmente. Por ello, con $F_n$ de (5) y el prefijo $B_n=b+\sum_{i<n}u_i x_i$, el error
$$
 \alpha-B_n-A F_n(t_n)
$$
es despreciable. Para cualquier orden fijo se conservan suficientes términos iniciales y se aplica la cota del resto del §4. Tras la selección diagonal del cuerpo, los $v^{(j)}$ de cualquier cola generan el espacio de coordenadas de $V$ sobre $K$, pues contienen múltiplos no nulos de una base racional. Los dos lemas aplicados a $P(Y+AW)$ dan
$$
 P(B_n+AW)\equiv0\quad\text{como polinomio en } W
$$
para todo $n$ suficientemente grande en la subsucesión. Así $D_vP(B_n)=0$ para cualquier vector fijo $v\in V$. Como $B_n\to\alpha$ y $V$ contiene algún vector racional no nulo, esto contradice (7).

**Caso de un grupo aislado de términos.** Si hay solo un número finito de símbolos no nulos, el de índice cero es no nulo y el último está en algún índice fijo $J$. En este caso $h(B_n)=o(H_n)$ por el intervalo de ceros anterior a $n$. El número de ceros consecutivos después de $n+J$ tiende a infinito en la subsucesión. Consideremos la función racional
$$
 R_n(T)=P\left(B_n+\sum_{j=0}^J
 \frac{u_{n+j}}{f_{n+j-1}\circ\cdots\circ f_n(T)}\right).
$$
Sus grados son acotados en función de $P,J$ y los coeficientes del numerador y denominador al reducir a denominador común tienen altura $o(H_n)$. Se tiene $R_n(t_n)$ despreciable, ya que el resto omitido lo es. Si ese valor racional fuera no nulo, sería al menos $\exp(-O(H_n))$ en valor absoluto por su altura. Así que $R_n(t_n)=0$ finalmente. El numerador se anula idénticamente, pues una raíz racional de un polinomio no nulo de grado acotado y coeficientes de altura $o(H_n)$ tiene altura $o(H_n)$ por el teorema de la raíz racional. Sin embargo $h(t_n)\sim H_n$.

El coeficiente de $T^{-1}$ de $R_n(T)$ en infinito es $D_{u_n}P(B_n)$, porque los otros términos de la suma empiezan en orden al menos dos. Luego $D_vP(B_n)=0$ para un generador racional fijo $v\ne0$ de la recta del primer símbolo. Pasando al límite volvemos a contradecir (7). Esto prueba la versión de rectas finitas.

Para obtener el teorema 1 usamos (4). El espacio vectorial generado por las diferencias $b_n-b_{n-1}$ que reaparecen infinitas veces coincide con el de las diferencias entre los pesos que reaparecen infinitas veces. Una inclusión es inmediata una vez suprimidas las excepciones. Para la otra se une una aparición tardía de un peso frecuente a una aparición posterior de otro, y se suman las diferencias intermedias. Las dependencias afines en las direcciones complementarias tienen término constante racional por (4), y al eliminar esas coordenadas las restantes son algebraicamente independientes. En la partición se usan los $r$ vectores unitarios, de dimensión afín $r-1$. Proyectando sobre cualesquiera $r-1$ coordenadas la dimensión se mantiene. $\square$

## 6. Demostración del teorema 2

La fórmula (4) da el caso constante. Si $u_n\ne0$ y el siguiente índice no nulo es $m$, al truncar después de $n$ el resto es
$$
 u_m x_m+\sum_{i>m}u_i x_i=\exp((-1+o(1))H_m)
$$
en valor absoluto. En efecto $|u_m|$ está entre $e^{-o(H_m)}$ y $e^{o(H_m)}$, y el resto posterior es a lo sumo $\exp((-2+o(1))H_m)$. La aproximación racional tiene altura $O(H_n)$ y el error no es cero. Si $m-n$ crece sin cota en una subsucesión, se tiene $H_m/H_n\to\infty$ en ella. Esto da aproximaciones no exactas mejores que cualquier potencia del denominador y, por la separación entre racionales, obliga a que la suma sea irracional. Es por tanto un número de Liouville.

En el caso restante la trascendencia ya se deduce de la versión de rectas finitas en dimensión uno. Probamos además (2). Si fallase para un grado fijo, habría polinomios $P$ no nulos de ese grado o menor, $L=\log(2+\|P\|_\infty)\to\infty$ y $M=-\log|P(\alpha)|$ con $M/L\to\infty$. Elegimos $n$ con $H_n\asymp\sqrt{LM}$, posible por (3), y pasamos a una subsucesión de índices estrictamente crecientes. Los coeficientes de $P$ tienen altura $o(H_n)$ y los incluimos en $K$. Podemos fijar el grado en la subsucesión. El polinomio de clases es no nulo y $P(\alpha)$ es despreciable.

En la diagonal de los $u_{n+j}$ hay elementos no nulos después de cualquier desplazamiento fijo, porque los huecos están acotados. Aplicamos los lemas 1 y 2 a $P(Y+W)$ en dimensión uno. Concluimos que $P(B_n+W)$ sería idénticamente cero finalmente en la subsucesión. Esto es imposible por su coeficiente principal. $\square$

**Variante.** Para la cota (2) en dimensión arbitraria basta que algún número fijo de pesos consecutivos $u_i$ genere $\mathbb Q^s$ en cada ventana suficientemente tardía de esa longitud. En efecto, en cada ventana queda algún menor no nulo en la diagonal y se aplica la misma prueba. Esta variante permite infinitas direcciones racionales.

## 7. Alcance

La racionalidad de la suma total interviene en (3) y en la altura de los prefijos de (4). Los dos teoremas son compatibles tanto con la sucesión de Sylvester como con un hipotético contraejemplo. En particular, la trascendencia de las subseries no permite deducir por sí sola la recurrencia pedida.
