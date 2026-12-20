# Aproximación racional de las sumas del problema 243

**Resultado parcial sin hipótesis de velocidad.** Sean $a_n$ enteros positivos estrictamente crecientes, $a_{n+1}/a_n^2\to1$ y $S=\sum 1/a_n\in\mathbb Q$. En la [nota de independencia](erdos-243-independencia.md) se da una reformulación de la pregunta de [Erdős](https://erdosproblemaday.com/problem/243) en términos de
$$
 A=\sum_{a_n>1}\frac1{a_n-1},\qquad B=\sum_n\frac1{a_n^2}.
$$

**Teorema.** Tanto $A$ como $B$ tienen exponente de irracionalidad exactamente 2. Lo mismo vale para
$$
 \sum_{n\ge1} u_n x_n,\qquad x_n=\sum_{i\ge n}\frac1{a_i},
$$
si los $u_n$ son racionales no nulos, $\sum_{i\le n}h(u_i)=o(\log a_n)$ y $u_{n+1}/u_n\to w$ con $w\in\mathbb R\setminus\{0,-1\}$. Se usa la altura logarítmica $h$ de una fracción reducida.

Esto significa que para cada $\varepsilon>0$ solo hay un número finito de racionales reducidos $p/q$ a distancia menor que $q^{-2-\varepsilon}$ del número en cuestión, y que ese número es irracional. El teorema de aproximación de Dirichlet da la cota contraria para el exponente.

El método usa aproximantes de Padé a lo largo de las colas. En un contexto de iteración cuadrática fija hay una estrategia de este tipo en la [prepublicación de Shawn Krisman](https://hexagonmath.org/pdf/2612.01211v1). Aquí se necesita permitir que el mapa varíe a cada paso. Demostramos directamente todas las afirmaciones sobre los determinantes y la aproximación.

## 1. Los determinantes en el límite

Pongamos $T(t)=t(t+1)$ y consideremos la serie de Laurent en infinito
$$
 f(t)=\sum_{j\ge0}\frac{w^j}{T^{\circ j}(t)}=\frac1t+w f(T(t)).
$$
Sea $\mathcal L(P)$ el coeficiente de $t^{-1}$ de $P(t)f(t)$ para un polinomio $P$. Sean
$$
 H_k=(\mathcal L(t^{i+j}))_{0\le i,j<k},\quad
 \Delta_k=\det H_k,\quad \Delta_0=1.
$$
Demostraremos que $\Delta_k\ne0$ para todo $k$. Si $\Delta_k\ne0$ escribimos $P_k$ para el polinomio mónico de grado $k$ que cumple $\mathcal L(t^jP_k)=0$ para $0\le j<k$, y $v_k=P_k(0)$. Denotamos por $e$ el primer vector de la base canónica y por $u_k^*=e^t H_k^{-1}e$ el elemento superior izquierdo de la inversa para $k\ge1$.

Para polinomios $A_0,B_0$ se cumple
$$
 \mathcal L\big(A_0(T)+t B_0(T)\big)=A_0(0)+w\mathcal L(B_0).
 \tag{1}
$$
La parte $1/t$ de $f$ da $A_0(0)$. Al multiplicar por $f(T)$, los términos polinómicos en $T$ no contribuyen al coeficiente buscado, y las potencias negativas $T^{-j}$ empiezan en $t^{-2j}$. Solo contribuye $tT^{-1}$.

Para los polinomios de grado $<2k$ pasamos a la base de las $T^i,tT^i$, $0\le i<k$. Salvo permutación es un cambio unitriangular. Por (1) y $t^2=T-t$, la matriz de la forma $\mathcal L(PQ)$ en esa base es
$$
 \begin{pmatrix}ee^t & wH_k\\ wH_k & -wH_k\end{pmatrix}.
$$
El complemento de Schur y la inversión de una perturbación de rango uno dan
$$
 \Delta_{2k}=(-1)^k w^{2k}\Delta_k^2(1+u_k^*/w),\qquad
 u_{2k}^*=\frac{u_k^*}{w+u_k^*}.
 \tag{2}
$$
Para la segunda igualdad se supone que el primer determinante no es nulo. La primera coordenada dual en la base indicada sigue siendo la evaluación en 0.

En grado $<2k+1$ se añade la dirección $P_k(T)$. En la parte de la matriz que omite el sumando de rango uno de la evaluación en 0, esa dirección tiene fila y columna cero por ortogonalidad. El bloque restante, sin el sumando $ee^t$, es invertible. El desarrollo del determinante tras agregar la evaluación en 0 da
$$
 \Delta_{2k+1}=(-1)^k w^{2k}\Delta_k^2 v_k^2,\qquad
 u_{2k+1}^*=1\quad(v_k\ne0).
 \tag{3}
$$
Para ver el último valor, la forma lineal de evaluación en 0 está representada para esa forma bilineal por $P_k(T)/v_k$, cuya evaluación en 0 es 1.

Comprobamos que los $v_j$ utilizados no se anulan. Si $P_{2k}(t)=A_0(T)+t B_0(T)$, $A_0$ es mónico de grado $k$ y $\deg B_0<k$. La ortogonalidad contra $tD(T)$ para $\deg D<k$ implica $A_0-B_0=P_k$. Contra $D(T)$ implica $w\mathcal L(B_0D)=-A_0(0)D(0)$. Por tanto
$$
 v_{2k}=\frac{w v_k}{w+u_k^*}.
 \tag{4}
$$
Para $P_{2k+1}$ el polinomio $B_0$ es mónico de grado $k$. La ortogonalidad contra $P_k(T)$ da
$$
 v_{2k+1}v_k=-w\mathcal L(P_k^2)=-w\Delta_{k+1}/\Delta_k .
 \tag{5}
$$
La igualdad de la norma con el cociente de determinantes se obtiene reemplazando la última potencia por $P_k$ en $H_{k+1}$.

Se empieza con $\Delta_1=1$, $u_1^*=1$, $P_1=t-w$ y $v_1=-w$. Las fórmulas (2) a (5) prueban por inducción en el índice $j$ que $\Delta_j v_j\ne0$ y
$$
 u_j^*=\frac1{1+w+\dots+w^{\nu_2(j)}}.
$$
En efecto, para $j=2k+1\ge3$ ya se dispone de $\Delta_{k+1}$. Para $j=2k$ el factor $w+u_k^*$ no se anula porque ninguna suma geométrica finita $1+w+\dots+w^l$ es cero para un real $w\ne-1$. El caso $w=0$ se excluyó desde el principio.

## 2. Series locales y aproximantes

Usamos $C_n,D_n,d_n$ como en la [nota de independencia](erdos-243-independencia.md), de modo que
$$
 t_n=1/x_n=a_n-d_n,\qquad
 t_{n+1}=t_n+t_n^2/d_n,\qquad d_n\to1,\qquad h(d_n)=o(n).
 \tag{6}
$$
Se tiene $H_n'=\log a_n\sim c\,2^n$ con $c>0$ y $h(t_n)=(1+o(1))H_n'$, pues $t_n=D_n/C_n$, con $\log C_n=o(n)$.

Consideramos una suma $\alpha=\sum u_i x_i$ o $\alpha=A$. En el segundo caso ponemos $u_i=1$ y $w=1$. Su prefijo $\beta_n$ hasta $n-1$ tiene altura a lo sumo $(1+o(1))H_n'$. En el primer caso se usa que los denominadores $D_i$ están anidados y el logaritmo del producto de los denominadores de los $u_i$ es $o(H_n')$. En el segundo basta el producto de los $a_i-1$ anteriores, omitiendo los ceros. Los prefijos están acotados en los dos casos.

A partir del paso $n$, dejamos $t_n=t$ como variable y obtenemos las funciones racionales $t_{n+j}(t)$ por (6). Escribimos
$$
 F_n(t)=\sum_{j\ge0}
 \frac{u_{n+j}}{u_n}\frac1{t_{n+j}(t)+\eta_{n+j}},
 \qquad
 \eta_i=\begin{cases}0&\text{para la suma ponderada},\\ d_i-1&\text{para } A.\end{cases}
$$
Se cumple $\alpha=\beta_n+u_n F_n(t_n)$. Coeficiente a coeficiente en $1/t$, $F_n$ tiende a la $f$ de la sección 1. Cada coeficiente de orden fijo tiene altura $o(H_n')$, pues solo intervienen un número fijo de términos de la cola y de operaciones racionales. Las series son uniformemente acotadas para $|1/t|$ suficientemente pequeño y $n$ grande, ya que cada iteración sustituye $Z=1/t$ por $d_i Z^2/(1+d_i Z)$ y los pesos relativos están acotados por una exponencial en $j$. Por las cotas de Taylor los errores tras un orden fijo se controlan uniformemente.

Fijado $k\ge1$, los determinantes $\Delta_k,\Delta_{k+1}$ de la sección 1 son no nulos. Lo mismo sucede, para $n$ grande, con los correspondientes a $F_n$. Sea $Q_{n,k}$ el polinomio mónico ortogonal de grado $k$ para $F_n$ y $P_{n,k}$ la parte polinómica de $Q_{n,k}F_n$. Por la ortogonalidad,
$$
 Q_{n,k}(t)F_n(t)-P_{n,k}(t)=
 c_{n,k}t^{-k-1}+O_k(t^{-k-2}),\qquad
 c_{n,k}\longrightarrow\Delta_{k+1}/\Delta_k\ne0 .
$$
En efecto $c_{n,k}$ es la forma lineal asociada a $F_n$ aplicada a $t^k Q_{n,k}$ y también a $Q_{n,k}^2$. Los coeficientes de $P_{n,k},Q_{n,k}$ son acotados y tienen altura $o(H_n')$ por la regla de Cramer.

En consecuencia el racional
$$
 r_{n,k}=\beta_n+u_n\frac{P_{n,k}(t_n)}{Q_{n,k}(t_n)}
$$
satisface las dos estimaciones
$$
 h(r_{n,k})\le (k+1+o(1))H_n',\qquad
 \log|\alpha-r_{n,k}|=-(2k+1+o(1))H_n'.
 \tag{7}
$$
En la primera, después de quitar los denominadores de los coeficientes, se homogeneizan numerador y denominador al mismo grado $k$. De este modo solo se paga $k h(t_n)$ por la evaluación conjunta. En la segunda se usa $|\log|u_n||=o(H_n')$. Para cualquier colección finita de grados $k$ los errores son uniformes. En particular $\alpha$ es irracional, pues si fuera racional la distancia no nula a $r_{n,k}$ sería al menos $\exp(-h(r_{n,k})-O(1))$.

## 3. Ajuste de la escala

Fijemos un entero grande $K$. Para todo denominador $q$ suficientemente grande elegimos $n$ con
$$
 K H_n'\le\log q<K H_{n+1}'.
$$
Ponemos $k=\lceil \log q/H_n'\rceil+2$, de modo que $K+2\le k\le 3K+3$ y
$$
 (k-3)H_n'<\log q\le(k-2)H_n'.
$$
Sea $r_{n,k}=r/s$ en forma reducida. Por (7), $qs|\alpha-r/s|\to0$ uniformemente a esta escala. Si $p/q\ne r/s$, para $q$ grande
$$
 |\alpha-p/q|\ge\frac1{2qs}
 \ge \exp\big(-\log q-(k+1+o(1))H_n'\big).
$$
Si $p/q=r/s$, se usa directamente la segunda parte de (7). En ambos casos se obtiene
$$
 |\alpha-p/q|\ge q^{-2-O(1/K)-o(1)}.
$$
Haciendo $K$ arbitrariamente grande queda probada la cota 2.

Para incluir $B$ observamos que $x_i^2-x_{i+1}^2=2x_i/a_i-1/a_i^2$ y $x_i/a_i=x_{i+1}/d_i$. Por tanto
$$
 B=2\sum_{i\ge1}\frac{x_{i+1}}{d_i}-S^2.
$$
Los pesos $1/d_i$ satisfacen las condiciones con $w=1$. Añadir una constante racional y multiplicar por un racional no nulo conserva el exponente, como se ve transportando las aproximaciones en ambos sentidos con un factor acotado en los denominadores. $\square$

## 4. Una restricción aritmética para todos los pasos

Como aplicación, volvamos a $D_n=q_0\prod_{i<n}a_i$ donde $q_0 S$ es entero, y consideremos el entero
$$
 M_n=D_n\sum_{1\le i<j<n}\frac1{a_i a_j}.
$$
Sea $E=(S^2-B)/2$. Por el teorema su exponente de irracionalidad es 2. Para todo $b$ entero con $|b|\le \exp(o(\log a_n))$,
$$
 \frac{M_n}{a_n-b}=C_n E+O(a_n^{-1+o(1)}).
 \tag{8}
$$
En efecto la cola de la suma doble es $O(1/a_n)$ y $D_n=C_n a_n-C_{n+1}$. Para todo $\varepsilon>0$ se obtiene
$$
 \operatorname{dist}\left(\frac{M_n}{a_n-b},\mathbb Z\right)
 \gg_\varepsilon C_n^{-1-\varepsilon},\qquad
 \gcd(M_n,a_n-b)\le a_n^{1/2+o(1)}.
$$
Para la primera cota usamos $\|rE\|\gg_\varepsilon r^{-1-\varepsilon}$ para cualquier entero $r\ge1$ y $\log C_n=o(\log a_n)$. Para la segunda, el racional $M_n/[C_n(a_n-b)]$ aproxima $E$ con error $\le a_n^{-1+o(1)}$. Su denominador reducido es como mínimo $a_n^{1/2-o(1)}$ por el exponente exacto y como máximo $C_n(a_n-b)/\gcd(M_n,a_n-b)$. Las cotas son uniformes para cada envolvente de la forma $|b|\le a_n^{\eta_n}$, $\eta_n\to0$.

Estas restricciones valen tanto para una cola de Sylvester como para un posible contraejemplo. No se ha deducido la recurrencia de ellas.
