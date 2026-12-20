# El problema 243 y las sumas con denominador desplazado

Este texto contiene un resultado parcial. No se presupone una velocidad para el límite de la [pregunta de Erdős](https://erdosproblemaday.com/problem/243). La demostración no ha pasado por revisión externa.

## 1. Enunciado

Sean $a_n$ enteros positivos estrictamente crecientes tales que
$$
 \frac{a_{n+1}}{a_n^2}\longrightarrow 1,\qquad
 S=\sum_{n\ge1}\frac1{a_n}\in\mathbb Q.
 \tag{1}
$$
Para $b\in\mathbb Z_{\ge0}$ y $m\in\mathbb Z_{\ge1}$, escribimos
$$
 S_{b,m}=\sum_{n:\,a_n>b}\frac1{(a_n-b)^m}.
$$
Se pueden suprimir más términos iniciales sin afectar a las afirmaciones de independencia algebraica.

**Teorema.**

1. Los números $S_{0,m}$ para $m\ge2$ junto con todos los $S_{b,m}$ para $b\ge2,\ m\ge1$ son algebraicamente independientes sobre $\mathbb Q$.
2. Si no se cumple finalmente $a_{n+1}=a_n^2-a_n+1$, se pueden añadir **todos** los $S_{1,m}$ para $m\ge1$ conservando la independencia algebraica.

La independencia de una familia infinita significa que entre cualesquiera términos distintos de una subfamilia finita no hay ninguna relación polinómica no nula con coeficientes racionales.

**Corolario.** Bajo (1) son equivalentes las tres condiciones siguientes.

- Se cumple finalmente la recurrencia de Sylvester.
- $2S_{1,1}-S_{0,2}\in\mathbb Q$.
- Los dos números $S_{1,1}$ y $S_{0,2}$ son algebraicamente dependientes sobre $\mathbb Q$.

En efecto, si vale la recurrencia, $x_n=\sum_{j\ge n}1/a_j=1/(a_n-1)$ en una cola por telescopado. En esa cola
$$
 x_n^2-x_{n+1}^2
 =\frac{2x_n}{a_n}-\frac1{a_n^2}
 =\frac2{a_n-1}-\frac2{a_n}-\frac1{a_n^2}.
$$
La suma de las diferencias es racional. Esto da la segunda condición, que implica la tercera. La segunda parte del teorema da la vuelta a la primera.

El punto pendiente para la conjetura completa es deducir alguna de estas tres condiciones de (1) sin hipótesis adicionales. La independencia del primer apartado vale incluso en el caso de Sylvester.

## 2. La variable que describe una cola

Definimos $D_n=q\prod_{i<n}a_i$, donde $q$ es un denominador de $S$, y ponemos
$$
 C_n=D_nx_n\in\mathbb Z_{>0},\qquad d_n=C_{n+1}/C_n.
$$
Se tienen
$$
 C_{n+1}=a_nC_n-D_n,\quad
 d_n=a_n-\frac1{x_n}=\frac{a_n^2x_{n+1}}{1+a_nx_{n+1}}\longrightarrow1.
$$
La última igualdad usa $x_n=1/a_n+x_{n+1}$ y el límite usa $x_{n+1}\sim1/a_{n+1}$, pues los denominadores acaban creciendo al menos como la potencia $3/2$ del anterior. Por tanto $\log C_n=o(n)$. Además,
$$
 a_{n+1}=f_n(a_n),\qquad
 f_n(T)=T^2/d_n-T+d_{n+1}.
 \tag{2}
$$
En efecto $D_{n+1}/C_{n+1}=a_n(a_n-d_n)/d_n$. Si $d_n=1$ una vez suficientemente tarde, (2) implica que $d_{n+1}$ es entero, luego vale 1. Esto se propaga. Si falla la recurrencia final, por tanto, $d_n\ne1$ para todo $n$ suficientemente grande.

Pondremos $z_n=1/a_n$ y $H_n=\log a_n$. Como $H_{n+1}=2H_n+o(1)$ y $H_n$ tiende a infinito, $H_n\sim c\,2^n$ con $c>0$. En efecto, $2^{-n}H_n$ tiene incrementos sumables y su límite es positivo al tomar un índice inicial con $H_n$ grande y $|H_{i+1}-2H_i|\le1$ para $i\ge n$.

Fijamos una familia finita de parejas $(b_j,m_j)$ como en la parte del teorema que se quiera probar. Escribamos $R_j(T)=(T-b_j)^{-m_j}$ y $\alpha_j=S_{b_j,m_j}$. Las sumas parciales
$$
 B_{n,j}=\sum_{i<n,\,a_i>b_j}R_j(a_i)
$$
son racionales acotados cuyos denominadores tienen logaritmo $O(H_n)$, al dividir el producto de los $(a_i-b_j)^{m_j}$. Aquí usamos $\sum_{i<n}H_i=O(H_n)$.

Partiendo de una variable $T$ en el paso $n$, se iteran (2) y se suman los $R_j$ de las sucesivas iteraciones, incluida la inicial. Se obtiene una serie formal en $Z=1/T$, que denotamos por $F_{n,j}(Z)$. En concreto
$$
 F_{n,j}(Z)=\sum_{l\ge0}R_j(f_{n+l-1}\circ\cdots\circ f_n(1/Z)),
 \tag{3}
$$
con composición vacía para $l=0$. El término de índice $l$ empieza en grado $2^l m_j$. Todo coeficiente de grado fijo es una expresión racional fija en un número finito de los $d_{n+i}$, y tiene altura logarítmica $o(H_n)$. Usamos $h(u/v)=\log\max(1,|u|,|v|)$ en fracción reducida.

Para $n$ grande, $\alpha_j=B_{n,j}+F_{n,j}(z_n)$. Para cada $L$ fijo, el error al truncar $F_{n,j}$ antes del grado $L$ y evaluar en $z_n$ es $O_L(z_n^L)$. Para verlo, en la variable $Z$ cada iteración aplica
$$
 Z\longmapsto\frac{d_i Z^2}{1-d_i Z+d_i d_{i+1}Z^2}.
$$
Para $d_i,d_{i+1}\in[1/2,2]$, en un disco suficientemente pequeño el módulo de la imagen es a lo sumo $4|Z|^2$. Reduciendo el radio según los $b_j$ se obtiene convergencia absoluta uniforme y acotación en el disco. Las cotas de Taylor dan el error indicado.

## 3. Un lema para pasar de series formales a números

Damos la demostración para incluir la dependencia de los coeficientes en $n$. El método de aproximación por polinomios auxiliares se inspira en el [método de Mahler](https://faverjon.perso.math.cnrs.fr/AdamczewskiFaverjon_Nishioka.pdf). El argumento que sigue no necesita un teorema de especialización para sistemas autónomos.

Trabajaremos en una subsucesión infinita de índices. Consideremos todas las sucesiones racionales $d_{n+k}$ para $k\ge0$, así como $z_n$ y los $B_{n,j}$. Hay solo una cantidad numerable de polinomios con coeficientes racionales en estas sucesiones. Para cada uno en orden, conservamos un conjunto infinito de los índices anteriores sobre el que el polinomio se anula siempre o nunca. Por selección diagonal se obtiene una subsucesión creciente sobre la cual para cada polinomio una de esas dos alternativas vale finalmente.

Identificamos dos sucesiones que coincidan finalmente sobre esa subsucesión. Las expresiones racionales en los generadores, cuyos denominadores no sean idénticamente nulos en este sentido, forman entonces un cuerpo. Sea $K$ el subcuerpo generado solo por los $d_{n+k}$ sobre $\mathbb Q$, y escribamos $d^{(k)}$ para sus clases. Los elementos de $K$ tienen representantes racionales de altura logarítmica $o(H_n)$, pues cada uno usa un número fijo de operaciones. Denotaremos por $z$ y $B_j$ las clases de $z_n$ y $B_{n,j}$. Separamos claramente la indeterminada $Z$ del elemento $z$.

Para cada $j$, agrupando los coeficientes de (3) grado a grado se obtiene $\mathcal F_j(Z)\in K[[Z]]$. No hace falta evaluar una serie infinita en un cuerpo abstracto. Las evaluaciones y sus errores se tratarán a cada orden finito en las sucesiones iniciales.

**Lema.** Si $\mathcal F_1,\ldots,\mathcal F_s$ son algebraicamente independientes sobre $K(Z)$, entonces $\alpha_1,\ldots,\alpha_s$ son algebraicamente independientes sobre $\mathbb Q$.

**Demostración.** En primer lugar $z$ es trascendente sobre $K$. En un polinomio no nulo en $z$, el término de menor grado con coeficiente no nulo domina a los demás, ya que cada coeficiente no nulo tiene módulo entre $\exp(-o(H_n))$ y $\exp(o(H_n))$, mientras que $z_n=\exp(-H_n)$.

Supongamos que $P(\alpha_1,\ldots,\alpha_s)=0$ para un polinomio racional no nulo $P$. Tras reordenar, elegimos $Y_*=(B_1,\ldots,B_r)$ como subconjunto maximal de los $B_j$ algebraicamente independiente sobre $K(z)$, permitiendo $r=0$. El cuerpo $E=K(z,B_1,\ldots,B_s)$ es una extensión finita de $E_0=K(z,Y_*)$. Escribimos $B=(B_1,\ldots,B_s)$ y tomamos indeterminadas $W=(W_1,\ldots,W_s)$.

El polinomio $P(B+W)\in E[W]$ es no nulo. Su norma desde $E$ hacia $E_0$ es un polinomio no nulo en $E_0[W]$, múltiplo de $P(B+W)$ en $E[W]$. Esto se ve tomando el determinante de la multiplicación en una base de la extensión y usando la matriz adjunta. Al quitar denominadores se obtiene un polinomio no nulo
$$
 A(Z,Y,W)\in K[Z,Y,W],\qquad Y=(Y_1,\ldots,Y_r),
$$
tal que $A(z,Y_*,W)$ sigue siendo múltiplo de $P(B+W)$. En particular, con representantes de los coeficientes en la subsucesión, para todo $n$ suficientemente grande se tiene exactamente
$$
 A_n(z_n,Y_{*,n},\alpha-B_n)=0.
 \tag{4}
$$
Esto solo usa una identidad entre polinomios de grado finito cuyas identidades de coeficientes valen finalmente.

Por independencia formal,
$$
 A(Z,Y,\mathcal F(Z))=Z^e G(Z,Y),\qquad
 G\in K[[Z]][Y],\quad G(0,Y)\ne0
 \tag{5}
$$
para algún $e\ge0$. Escribamos $g=\deg_Y G$. Denotemos por $[G]_{<L}$ su truncamiento antes del grado $L$ en $Z$. Para cada $L$ fijo, (4), (5) y el error de truncamiento de (3) implican
$$
 \left|[G]_{<L,n}(z_n,Y_{*,n})\right|
 \le \exp\big((-L+o(1))H_n\big).
 \tag{6}
$$
En detalle se trunca (3) antes del grado $L+e$ en (4), se descartan potencias de $Z$ de grado al menos $L+e$, y se divide por $z_n^e$. Todos los coeficientes que aparecen tienen altura $o(H_n)$ y los $B_{n,j}$ son acotados. El número de operaciones es fijo para este $L$.

Fijemos un entero $C$ tal que $H_n+\sum_{j\le r}h(B_{n,j})\le C H_n$ para $n$ grande. Para cualquier polinomio no nulo $Q\in K[Z,Y]$ con $\deg_Z Q,\deg_Y Q\le d$ se cumple
$$
 \left|Q_n(z_n,Y_{*,n})\right|\ge
 \exp\big((-Cd-o(1))H_n\big)
 \tag{7}
$$
para $n$ grande. En efecto $z,Y_*$ son algebraicamente independientes sobre $K$, así que el valor racional no se anula finalmente. Su denominador divide el producto de los denominadores de las variables elevados a $d$ y los de los coeficientes. El logaritmo de este último factor es $o(H_n)$ para $Q$ fijo.

Pongamos $L=(C+1)d$. Para $d$ suficientemente grande hay un $Q$ no nulo de esos grados que es múltiplo de $G$ módulo $Z^L$. Para justificarlo, en el espacio de polinomios en $Y$ de grado total a lo sumo $d$ sobre $K[Z]/(Z^L)$, la multiplicación por $G$ desde el subespacio de grado a lo sumo $d-g$ es inyectiva. El primer coeficiente no nulo en $Z$ del multiplicando se multiplica por $G(0,Y)\ne0$. Por ello la codimensión de la imagen sobre $K$ es
$$
 L\left(\binom{d+r}r-\binom{d-g+r}r\right).
$$
Esta cantidad es $O(d^r)$ si $r\ge1$ y es cero si $r=0$. En cambio los posibles $Q$ forman un espacio de dimensión $(d+1)\binom{d+r}r$ que se inyecta al reducir módulo $Z^L$. La intersección es pues no trivial.

Fijamos ese $d$ y escribimos $Q\equiv GV\bmod Z^L$, con $V$ truncado antes del grado $L$. Al evaluar, los coeficientes de $V$ y del cociente de $Q-[G]_{<L}V$ por $Z^L$ son de altura $o(H_n)$. Por (6) resulta
$$
 |Q_n(z_n,Y_{*,n})|\le \exp\big((-L+o(1))H_n\big),
$$
contradiciendo (7). Esto prueba el lema. $\square$

## 4. De una dependencia formal a una identidad de funciones racionales

Por comodidad trabajamos en $K((T^{-1}))$ con $T=1/Z$. Para $k\ge0$ sea
$$
 f^{(k)}(T)=T^2/d^{(k)}-T+d^{(k+1)}.
$$
Llamemos $\mathbf F_k(T)$ al vector de series de (3) con inicio en $n+k$, tomando las clases de los coeficientes. Con $\mathbf R=(R_1,\ldots,R_s)$ se tiene
$$
 \mathbf F_k(T)=\mathbf R(T)+\mathbf F_{k+1}(f^{(k)}(T)).
 \tag{8}
$$

Si hay una dependencia algebraica en $k=0$ sobre $K(T)$, probaremos que hay constantes $c_j\in K$, no todas nulas, y funciones $g_k\in K(T)$ tales que para todo $k\ge0$
$$
 g_k(T)-g_{k+1}(f^{(k)}(T))=R(T),
 \qquad R(T)=\sum_{j=1}^s c_j R_j(T).
 \tag{9}
$$

Ordenamos los monomios en $W$ primero por grado total y luego lexicográficamente. En $k=0$ tomamos una relación polinómica $P_0(T,\mathbf F_0(T))=0$ de monomio principal mínimo y normalizamos a 1 su coeficiente. Es única para ese monomio, porque la diferencia tendría monomio principal menor.

El monomio mínimo se conserva al pasar de $k$ a $k+1$. En efecto una relación del paso $k+1$ se transporta al paso $k$ mediante $T\mapsto f^{(k)}(T)$ y $W\mapsto W-\mathbf R(T)$, conservando el monomio principal. Para la dirección inversa se escribe
$$
 P_k(T,W+\mathbf R(T))=A(f^{(k)}(T),W)+T B(f^{(k)}(T),W)
$$
con $A,B\in K(T)[W]$, utilizando la base $1,T$ de $K(T)$ sobre $K(f^{(k)}(T))$. Al sustituir $W=\mathbf F_{k+1}(f^{(k)}(T))$ se obtiene cero. Los dos sumandos deben anularse separadamente, pues si no son nulos sus órdenes en $T^{-1}$ tienen paridad distinta. La sustitución por $f^{(k)}$ en las series de Laurent es inyectiva. Así $A$ da una relación en el paso $k+1$ con el mismo monomio principal y coeficiente 1, y $B$ ha de ser cero por minimalidad. Se concluye por inducción que existen las relaciones mínimas normalizadas $P_k$ y satisfacen
$$
 P_k(T,W)=P_{k+1}(f^{(k)}(T),W-\mathbf R(T)).
 \tag{10}
$$

Sea $l\ge1$ el grado total común en $W$. Cada coeficiente $v_k(T)$ de su parte homogénea de grado $l$ cumple $v_k=v_{k+1}\circ f^{(k)}$. El grado como aplicación racional se duplica con cada composición, de modo que $\deg v_0$ sería divisible por $2^j$ para todo $j$ si $v_0$ no fuera constante. Por tanto las partes de grado $l$ coinciden con un mismo polinomio homogéneo $H(W)$ sobre $K$.

La parte de grado $l-1$ de (10) difiere de la parte correspondiente de $P_{k+1}$ compuesta en $T$ en el término $-\sum_j R_j(T)\partial_j H(W)$. Como $K$ tiene característica cero, algún monomio en los $\partial_jH$ tiene un vector de coeficientes no nulo. Tomando su coeficiente en (10) se obtiene (9), incluyendo el signo en la definición de los $c_j$. Las fracciones simples de polos y órdenes distintos son linealmente independientes sobre $K$, así que $R\ne0$.

## 5. Exclusión de la identidad por sus polos

Los únicos polos posibles de $R$ son los enteros no negativos del conjunto finito $\mathcal B=\{b_j\}$. Además $R$ se anula en infinito. De (9),
$$
 2\deg g_{k+1}\le\deg g_k+\deg R,
$$
luego los grados están acotados por un entero $D$ fijo. Si $g_k$ tuviera un polo en infinito, su orden sería el doble del orden de $g_{k+1}$ en infinito, lo que no puede continuar indefinidamente. Los valores $g_k(\infty)$ son todos iguales y podemos sustraer la constante común.

Sean $E_k$ los conjuntos de polos finitos de $g_k$ en una clausura algebraica de $K$. La identidad (9) exige
$$
 (f^{(k)})^{-1}(E_{k+1})\subset E_k\cup\mathcal B.
 \tag{11}
$$
Elegimos $L$ con $2^L>D$. Para $k\ge L$, cada $v\in E_k$ es la imagen, por una composición de entre 1 y $L$ de los mapas inmediatamente anteriores, de algún elemento de $\mathcal B$ o del punto crítico $d^{(i)}/2$ del primer mapa de la composición. De lo contrario todas sus preimágenes a lo largo de $L$ niveles evitarían $\mathcal B$ y los puntos críticos, y (11) daría $2^L$ polos distintos en $E_{k-L}$.

En particular esos polos están en $K$ y tienen representantes reales convergentes en la subsucesión. Todos sus límites son al menos $3/4$. En efecto los mapas de cualquier composición fija tienden coeficiente a coeficiente a $t\mapsto t^2-t+1$, cuyo mínimo real es $3/4$.

Ahora, para $k\ge L$ y $v\in E_{k+1}$, las dos raíces, contadas con multiplicidad, de $f^{(k)}(T)=v$ pertenecen a $E_k\cup\mathcal B$. Si ninguna es cero, ambas tienen límite al menos $3/4$. Esto contradice que su suma sea $d^{(k)}$, de límite 1. Por tanto una raíz es cero y la imagen es $d^{(k+1)}$. Hemos probado
$$
 E_k\subset\{d^{(k)}\}\qquad(k\ge L+1).
 \tag{12}
$$

De (9) y (12) se deduce que los únicos polos posibles de $R$ son $0$ y $d^{(k)}$, porque
$$
 f^{(k)}(T)-d^{(k+1)}=T(T-d^{(k)})/d^{(k)}.
$$
En la primera parte del teorema $1\notin\mathcal B$ y los $d^{(k)}$ tienden a 1 en sus representantes. En la segunda parte $d^{(k)}\ne1$ en el cuerpo $K$ por la ausencia de recurrencia final. En ambos casos $d^{(k)}\notin\mathcal B$. Por consiguiente $R(T)=P(1/T)$ con $P$ un polinomio no nulo que solo contiene grados $\ge2$.

Para terminar, fijemos $k\ge L+1$ y escribamos $d=d^{(k)}$. La simetría $f^{(k)}(T)=f^{(k)}(d-T)$ en (9) da
$$
 g_k(T)+R(d-T)=g_k(d-T)+R(T).
$$
El lado izquierdo solo puede tener polo en $d$, el derecho solo en 0, y ambos se anulan en infinito. De ahí $g_k(T)=-R(d-T)$. Al aplicar también esto al paso siguiente y sustituir en (9) se obtiene
$$
 P(1/T)+P(1/(d-T))=P(1/T+1/(d-T)).
 \tag{13}
$$
Si el coeficiente principal de $P$ es $\lambda$ y su grado es $m\ge2$, la diferencia del lado derecho menos el izquierdo tiene en $T=0$ coeficiente $m\lambda/d\ne0$ en $T^{1-m}$. Es imposible (13).

Queda descartada toda dependencia de las series formales. El lema de la sección 3 prueba las dos afirmaciones del teorema. $\square$

## 6. Consecuencia para series de funciones racionales

Por ejemplo, si $R(T)\in\mathbb Q(T)$ se anula en infinito, tiene todos los polos en los enteros no negativos y no es un múltiplo de $1/T$, en un hipotético contraejemplo $\sum_{n\ge n_0}R(a_n)$ sería trascendente para todo inicio posterior a los polos. Basta descomponer en fracciones simples y usar la racionalidad de $S$. Si 1 no es polo, la conclusión vale incluso con recurrencia final.

Este resultado no da por sí mismo una relación polinómica entre $S_{1,1}$ y $S_{0,2}$. La identidad del corolario la proporciona cuando ya se sabe que hay una cola de Sylvester.

## 7. Una cota de aproximación que se desprende de la prueba

Para cualquiera de las familias finitas $\alpha=(\alpha_1,\ldots,\alpha_s)$ del teorema y para cada grado fijo $l$ hay una constante $M=M(\alpha,l)$ tal que, para todo polinomio no nulo $P\in\mathbb Z[W_1,\ldots,W_s]$ de grado total a lo sumo $l$,
$$
 |P(\alpha)|\ \ge\ (2+\|P\|_\infty)^{-M},
 \tag{14}
$$
donde $\|P\|_\infty$ es el máximo módulo de los coeficientes.

En efecto, si esto fallara, tomaríamos polinomios $P_j$ tales que $\Lambda_j=\log(2+\|P_j\|_\infty)$ y $V_j=-\log|P_j(\alpha)|$ satisfacen $V_j/\Lambda_j\to\infty$. El teorema excluye valores nulos y obliga a que $\Lambda_j\to\infty$. Escogemos $n_j$ con $H_{n_j}$ comparable a $\sqrt{\Lambda_j V_j}$, lo que es posible por $H_{n+1}/H_n\to2$. Pasamos a índices estrictamente crecientes. Tenemos $\Lambda_j=o(H_{n_j})$ y $V_j/H_{n_j}\to\infty$.

En la selección diagonal de la sección 3, sobre estos índices, incluimos además las sucesiones de coeficientes de $P_j$ en $K$. Son un número fijo de sucesiones y tienen altura $o(H_{n_j})$. Los argumentos de las secciones 4 y 5 siguen siendo válidos, pues solo se usaron límites reales de los mapas $f^{(k)}$ y de los polos prescritos, y las caracterizaciones algebraicas no exigen que los $c_j$ sean constantes reales. La clase de los $P_j$ define un polinomio no nulo $P$ sobre $K$.

La construcción de la norma da de nuevo un múltiplo de $P(B+W)$ en el cuerpo $E$. Los coeficientes del multiplicador evaluados en la subsucesión tienen altura $O(H_{n_j})$, ya que son expresiones racionales fijas en $z$, los $B_i$ y elementos de $K$. Como $\alpha-B_{n_j}$ está acotado, el valor en (4) tiene módulo a lo sumo $\exp(-V_j+O(H_{n_j}))$. Este error es menor que $z_{n_j}^L$ para todo $L$ fijo y $j$ suficientemente grande. Así (6) se conserva y se llega a la misma contradicción con (7).

En particular ningún elemento irracional del cuerpo generado por una familia finita del teorema es un número de Liouville. Para un cociente de dos polinomios fijos con coeficientes enteros basta aplicar (14) tras multiplicar por el denominador del cociente y el del aproximante racional. Para las dos sumas del corolario se obtiene la cota más precisa y exacta en la [nota sobre exponentes](erdos-243-exponentes.md).
