# Qué permanece cierto si los vectores tardan en cambiar de dirección

[Problema 243](../README.es.md) · [Caso de longitudes acotadas](erdos-243-gram.md) · [Lemas en Lean](../lean/Erdos243/Intervals.lean) · [Pruebas numéricas](../checks/verificar-243-tramos.py)

**Nota de trabajo.** Los lemas escalares de los apartados 2 y 7 están formalizados. El argumento de dimensión dos está escrito en papel y queda pendiente de revisión independiente.

## 1. Enunciado

Sean $C_i,D_i,a_i$ enteros positivos con
$$
 C_{i+1}=a_i C_i-D_i,\qquad D_{i+1}=a_i D_i,\qquad C_{i+1}/C_i\longrightarrow1.
$$
Escribimos $h_i=C_{i+1}-C_i$, $G_i=\gcd(C_i,D_i)$. Suponemos que falla la recurrencia de Sylvester. Por tanto $C_i\to\infty$ y $h_i\ne0$ finalmente. Consideramos dos columnas de residuos que juntas dan los vectores
$$
 Z_i\in\mathbb Z^2,\qquad Z_{i+1}=a_i Z_i+C_{i+1}V_i,\quad
 V_i\in\mathbb Z^2,\qquad \|Z_i\|\ll\sqrt{C_i}.
$$
Suponemos que en cada cola hay dos vectores independientes. Un cero tardío forzaría ceros para siempre por la congruencia y la cota. Una vez descartado el prefijo, dividimos los índices en tramos maximales de vectores proporcionales. El tramo $j$ empieza en $n_j$, termina en $e_j=n_{j+1}-1$ y tiene longitud $\ell_j=n_{j+1}-n_j$.

**Sin restricción sobre las longitudes.** Escribamos $Z_i=w_i U_j$ en el tramo $j$, con $U_j$ entero primitivo y $w_i$ entero no nulo. Existen constantes uniformes tales que en todos los tramos suficientemente tardíos
$$
 1\le |w_i|\ll1,\qquad C_i\asymp C_{n_j},\qquad h_i=m_j w_i^2. \tag{1}
$$
Cada $m_j$ es racional y sus denominadores están acotados. En particular, los saltos de cada tramo tienen el mismo signo y sus valores absolutos son comparables.

**Longitudes que pueden crecer.** Definamos
$$
 R_j=\max(\ell_j,\ell_{j+1}),\qquad
 \epsilon_j=\max_{n_{j-1}\le i<n_{j+3}}\frac{|h_i|}{C_i}.
$$
Bajo la hipótesis adicional
$$
 R_j^2\epsilon_j\longrightarrow0, \tag{2}
$$
el divisor $G_i$ se estabiliza y los $a_i$ tardíos son coprimos dos a dos. Además
$$
 C_i^{2/5}=o(h_i),\quad 0<h_i=o(C_i^{3/5}),\qquad
 i^{5/3}=o(C_i),\quad C_i=o(i^{5/2}), \tag{3}
$$
donde la primera relación significa $h_i/C_i^{2/5}\to+\infty$. Existe una representación con matrices racionales simétricas definidas positivas $A_i$, un racional $I>0$ y vectores $Y_i\in\mathbb Q^2$ de denominadores acotados,
$$
 A_{i+1}=A_i+Y_iY_i^\top,\quad
 C_i=\det(A_i)/I,\quad Z_i=\operatorname{adj}(A_i)Y_i/I,\quad
 a_iY_i-Y_{i+1}\in A_{i+1}\mathbb Z^2. \tag{4}
$$
Si además $\ell_j\asymp\ell_{j+1}$, se obtiene $h_i\asymp\sqrt{C_i}>0$, $C_i\asymp i^2$ y los $Y_i$ pertenecen a un conjunto finito.

Para situar el alcance, si $|h_i|/C_i=O(1/i)$ y $\ell_j=o(\sqrt{n_j})$, se cumple (2). Las dos columnas siguen siendo una hipótesis. No se conoce cómo deducir su existencia de la racionalidad original.

## 2. Un extremo controla el intervalo entero

Supongamos que en $m\le i<e$ se cumple $u_{i+1}\equiv a_i^2 u_i\pmod{C_{i+1}}$ para enteros $u_i$. Esto vale para un producto de dos residuos lineales. Si
$$
 u_i h_e=u_e h_i\qquad(m<i<e),
$$
entonces
$$
 C_{m+1}\mid u_m h_e-u_e h_m. \tag{5}
$$
La ventaja de (5) es que $e$ puede estar lejos de $m$ y no hay que cancelar ningún factor en una congruencia.

En efecto, para $m\le n\le e+1$ pongamos
$$
 H_n=C_m C_n\sum_{m\le i<n}\frac{u_i}{C_i C_{i+1}}.
$$
Son enteros. Se empieza con $H_m=0,H_{m+1}=u_m$ y, usando $C_n H_{n+1}=C_{n+1}H_n+C_m u_n$, se obtiene
$$
 H_{n+2}=(a_{n+1}+a_n)H_{n+1}-a_n^2H_n+
 C_m\frac{u_{n+1}-a_n^2u_n}{C_{n+1}}.
$$
Al multiplicar la suma que define $H_e$ por $h_e$, la parte a partir de $m+1$ se calcula con $h_i/(C_i C_{i+1})=1/C_i-1/C_{i+1}$. Resulta
$$
 C_{m+1}(H_{e+1}-H_e-u_e)=u_m h_e-u_e h_m.
$$
Así queda probado (5).

Si $|u_i||h_e|+|u_e||h_i|<C_{i+1}$ para todo $m\le i<e$, una inducción hacia atrás da $u_i h_e=u_e h_i$ en todo el intervalo. En particular basta $|u_i|C_e\le K C_i$ para $m\le i\le e$ y $m$ suficientemente grande en función de $K$, pues $|h_i|/C_i\to0$. Estas afirmaciones se verifican en [`endpoint_dvd`, `endpoint_exact` y `eventually_endpoint_exact`](../lean/Erdos243/Intervals.lean).

Apliquémoslo con $u_i=w_i^2$ y $e=e_j$. Dentro del tramo $w_{i+1}\equiv a_i w_i\pmod{C_{i+1}}$ por la primitividad de $U_j$. Si $[v,w]$ denota el determinante de dos columnas, entonces
$$
 B_j=[Z_e,Z_{e+1}]/C_{e+1}=[Z_e,V_e]
$$
es un entero no nulo acotado y divisible por $w_e$. De aquí se deduce $|w_e|\ll1$ y $\|U_j\|\asymp\sqrt{C_e}$, ya que las normas de los dos vectores son $O(\sqrt{C_e})$ y su determinante tiene magnitud al menos $C_{e+1}$. Así $w_i^2 C_e\ll C_i$. Por el [lema para cuadrados](../lean/Erdos243/Intervals.lean), $h_i=m_j w_i^2$ en todo el tramo, con $m_j=h_e/w_e^2$.

## 3. Acotación uniforme de todos los multiplicadores

Definamos las matrices y los vectores de cinco coordenadas
$$
 F_i=\sum_{k=i_0}^{i-1}\frac{Z_k Z_k^\top}{C_k C_{k+1}},\qquad
 P_i=(C_i,C_i F_i,C_i\det F_i),
$$
donde $i_0$ es un inicio de tramo fijo. En $\mathbb R\oplus\operatorname{Sym}_2(\mathbb R)\oplus\mathbb R$ usamos la forma bilineal
$$
 \langle(x,M,z),(x',M',z')\rangle
 =xz'+x'z-\big(\det(M+M')-\det M-\det M'\big).
$$
Por la [identidad de Gram, §2](erdos-243-gram.md),
$$
 \langle P_i,P_k\rangle=C_i C_k\det(F_i-F_k)\in\mathbb Z. \tag{6}
$$
Se puede restar a todos los $F_i$ una misma matriz simétrica sin cambiar estos productos. En efecto, el lado derecho de (6) es invariante y solo emplearemos combinaciones lineales de los $P_i$.

Escribamos
$$
 X_j=C_{n_j},\qquad s_j=\sum_{n_j\le i<n_{j+1}}w_i^2,\qquad
 X_{j+1}=X_j+s_j m_j .
$$
En cada tramo $P_{i+1}-P_i=w_i^2 T_j$ con $T_j$ fijo. Para comprobarlo se puede restar $F_{n_j}$ a todas las matrices. En estas coordenadas, por telescopado,
$$
 P_i=(C_i,t_i U_jU_j^\top/X_j,0),\qquad t_i=\sum_{n_j\le k<i}w_k^2 .
$$
El cambio de coordenadas es lineal en las cinco componentes, pues $\det(F-H)$ es la suma de $\det F$, una forma lineal en $F$ y $\det H$. La igualdad se conserva al volver a las coordenadas iniciales.

Ponemos $q_{jk}=-\langle T_j,T_k\rangle$. Estos números tienen denominadores uniformemente acotados por (6) y por $T_j=(P_{e_j+1}-P_{e_j})/w_{e_j}^2$. Restando $F_{n_{j+1}}$, se ve que
$$
 q_{j,j+1}=b_j^2,\qquad b_j=\frac{[U_j,U_{j+1}]}{X_{j+1}}
       =\frac{B_j}{w_{e_j} w_{n_{j+1}}}.
$$
En efecto, las componentes matriciales de $T_j,T_{j+1}$ son $U_j U_j^\top/X_{j+1}$ y $U_{j+1}U_{j+1}^\top/X_{j+1}$ y sus componentes finales se anulan. Como $b_j^2\ne0$ y tiene denominador acotado, $|b_j|$ está separado de cero. Luego $|w_{n_{j+1}}|$ es acotado.

El determinante en la entrada a cada tramo también da $\|Z_{n_j}\|\asymp\sqrt{X_j}$. Como ambos multiplicadores extremos están acotados, $X_j\asymp C_{e_j}$. Por la monotonía de $C_i$ dentro del tramo y $C_{e_j+1}/C_{e_j}\to1$ esto prueba $C_i\asymp X_j$. La cota de $\|Z_i\|$ prueba ahora $w_i=O(1)$. Así se obtiene (1). En particular, $s_j\asymp\ell_j$ y los $b_j$ pertenecen a un conjunto finito de racionales no nulos.

## 4. Una identidad de cuatro tramos

A partir de aquí imponemos (2). Trabajaremos con cuatro tramos $j-1,j,j+1,j+2$. Usamos las abreviaturas
$$
 \begin{aligned}
 b&=b_{j-1},\quad c=b_j,\quad d=b_{j+1},\quad
 X=X_j,\quad X'=X_{j+1},\quad X''=X_{j+2},\\
 g&=m_{j-1},\quad h=m_j,\quad k=m_{j+1},\quad
 s=s_j,\quad s'=s_{j+1},\\
 L_j&=[U_{j-1},U_{j+1}],\quad L_{j+1}=[U_j,U_{j+2}],\\
 \tau_j&=q_{j-1,j+1},\quad \tau_{j+1}=q_{j,j+2},\quad
 \rho_j=q_{j-1,j+2},\quad
 \eta_j=\frac{s'd L_j+s b L_{j+1}}{X'} .
 \end{aligned}
$$
La identidad que permite tratar longitudes crecientes es
$$
 \eta_j^2=(s'd)^2\tau_j+(s b)^2\tau_{j+1}
       +ss'(\tau_j\tau_{j+1}+b^2 d^2-c^2\rho_j). \tag{7}
$$
En particular, $\eta_j$ tiene denominador acotado, porque es racional y su cuadrado lo tiene.

**Demostración.** Restamos $F_{n_{j+1}}$. Para las componentes matriciales usamos la base de columnas $(U_j,U_{j+1})/\sqrt{X'}$. Esto significa escribir cada matriz como $H M H^\top$ con esas columnas en $H$, de modo que su determinante es $c^2\det M$. En estas coordenadas $T_j$ y $T_{j+1}$ tienen matrices $\operatorname{diag}(1,0)$ y $\operatorname{diag}(0,1)$, ambas con componente final nula.

Las componentes finales de $T_{j-1},T_{j+2}$ son respectivamente $-s b^2/X'$ y $s' d^2/X'$. Basta emparejarlas con $P_{n_{j+1}}=(X',0,0)$ y usar $P_{n_{r+1}}=P_{n_r}+s_r T_r$. Sus entradas matriciales fuera de la diagonal en la base indicada son $-bL_j/(c^2X')$ y $-dL_{j+1}/(c^2X')$. En efecto, en coordenadas ordinarias las matrices son
$$
 \frac{U_{j-1}U_{j-1}^\top-sg\,U_jU_j^\top/X'}{X},
 \qquad
 \frac{U_{j+2}U_{j+2}^\top+s'm_{j+2}\,U_{j+1}U_{j+1}^\top/X'}{X''}.
$$
Para cambiar de base se expresan los dos vectores exteriores en función de $U_j,U_{j+1}$ tomando determinantes.

El vector $T=s'd^2T_{j-1}+sb^2T_{j+2}$ tiene componente final nula. Su matriz en la base elegida es
$$
 \frac1{c^2}
 \begin{pmatrix}
  s'd^2\tau_j+sb^2d^2 & -bd\eta_j\\
  -bd\eta_j & s'd^2 b^2+sb^2\tau_{j+1}
 \end{pmatrix}.
$$
Las entradas diagonales se obtienen emparejando con $T_{j+1}$ y $T_j$. Como $\langle T_r,T_r\rangle=0$, el determinante de esta matriz multiplicado por $c^2$ vale $-\langle T,T\rangle/2=ss'b^2d^2\rho_j$. Al desarrollar sale (7).

El mismo cálculo de $\langle T_{j-1},T_{j+1}\rangle$ da la identidad exacta
$$
 XX'\tau_j=L_j^2-sc^2 g X'+s b^2 k X. \tag{8}
$$

## 5. Elección de las raíces y control del signo

Se tiene $X'/X=1+O(R_j\epsilon_j)$ y lo mismo para $X''/X'$. En el sistema del apartado 4, los cuatro $T_r$ tienen primera componente $O(X'\epsilon_j)$, última $O(R_j/X')$ y matriz ordinaria $U_rU_r^\top/X'+O(R_j\epsilon_j)$ entrada a entrada. Para los dos exteriores se usan las fórmulas explícitas anteriores. De aquí
$$
 q_{rt}=\frac{[U_r,U_t]^2}{(X')^2}+O(R_j\epsilon_j),
 \qquad j-1\le r,t\le j+2.
$$
Los $q_{rt}$ son acotados de denominador acotado. Toman por tanto finitos valores y son finalmente no negativos. Definimos $u_j$ como la raíz cuadrada de $\tau_j$ con el signo de $L_j$ cuando $\tau_j\ne0$, y como cero en otro caso. Para $\tau_j\ne0$ ese signo queda definido finalmente. Los $u_j$ son de un conjunto finito y
$$
 L_j/X'=u_j+
 \begin{cases}
 O(R_j\epsilon_j)&u_j\ne0,\\
 O(\sqrt{R_j\epsilon_j})&u_j=0.
 \end{cases} \tag{9}
$$
Vale la misma estimación para $L_{j+1}/X'$ con $u_{j+1}$.

Por la identidad del plano
$$
 L_j L_{j+1}=b d X X''+c X'[U_{j-1},U_{j+2}]
$$
se obtiene $c^2\rho_j=(u_j u_{j+1}-bd)^2+o(1)$. Ambos lados sin el error toman finitos valores, así que hay igualdad exacta finalmente. Por (7),
$$
 \eta_j^2=(s'd u_j+s b u_{j+1})^2. \tag{10}
$$

Si $u_j$ fuera irracional, también lo sería $u_{j+1}$, ya que el paréntesis en (10) es racional. Dos raíces con signo de racionales solo pueden sumar un racional no nulo si ambas son racionales, como se ve dividiendo la diferencia de sus cuadrados por la suma. Esto se aplica incluyendo los factores racionales de las raíces. Así $\eta_j=0$ y la misma conclusión se propaga. Quedaría constante en valor absoluto $L_j/(s_j b_{j-1}b_j)$ en toda una cola. Es imposible porque $|L_j|\asymp X_j$ en esa cola y $s_j=o(X_j)$. Para esto último obsérvese que $1/C_{n_j}\le\epsilon_j$ y úsese (2). Todos los $u_j$ tardíos son por tanto racionales de denominadores acotados.

Podemos quitar el cuadrado de (10) con el signo positivo,
$$
 \eta_j=s'd u_j+s b u_{j+1}. \tag{11}
$$
Si las dos raíces son no nulas, (9) da una diferencia $O(R_j^2\epsilon_j)=o(1)$ entre estos racionales de denominadores acotados. Si las dos se anulan se aplica (10) directamente. En caso de una sola raíz nula, por ejemplo $u_j=0$, usamos también $L_j^2/(XX')=O(s\epsilon_j)$ por (8). La contribución del término nulo al error, dividida por la magnitud de $s b u_{j+1}$, es $O(s'\sqrt{\epsilon_j/s})=o(1)$ por (2). La otra contribución tiene error relativo $o(1)$ por (9). Esto determina el signo en (10). El caso $u_{j+1}=0$ es simétrico usando (8) en el índice siguiente.

## 6. Forma positiva y denominadores

Pongamos $E_j=(L_j-u_j X)/s$. Se tiene $E_j=o(X)$ por (9). Al sustituir en (11) y (8), usando $X'=X+sh$, se obtiene
$$
 b E_{j+1}=d(u_j h-E_j),\qquad
 X(b^2 k-c^2 g+2u_j E_j-u_j^2 h)=s(c^2gh-E_j^2).
$$
Son exactamente las dos igualdades de la [nota de Gram, §5](erdos-243-gram.md). Recordamos los pasos para precisar qué estimaciones intervienen. Si $t_j=E_j/c$, entonces
$$
 I=\frac{gh-t_j^2}{b^2 X}
$$
es constante en $j$, por sustitución de las dos igualdades. La forma $Q_j$ cuya matriz en la base $(U_{j-1},U_j)$ es $\left(\begin{smallmatrix}g&t_j\\ t_j&h\end{smallmatrix}\right)$ tiende a cero. En efecto, la inversa de la matriz de esa base tiene norma $O(X^{-1/2})$ y las tres entradas son $o(X)$. Además $\det Q_j=I/X$. La relación $b X U_{j+1}=L_jU_j-cX'U_{j-1}$ implica $Q_{j+1}U_j=Q_j U_j$. Si $J(x,y)=(-y,x)$, la diferencia de las formas es un múltiplo de $(JU_j)(JU_j)^\top$. Comparando determinantes y usando $h\ne0$,
$$
 Q_j-Q_{j+1}=\frac{I s_j}{X_jX_{j+1}}(JU_j)(JU_j)^\top. \tag{12}
$$
Si $I=0$ todas las formas se anularían por el límite. Al sumar (12) se obtiene que $Q_j/I$ es definida positiva, pues dos direcciones consecutivas son independientes. Su determinante $1/(IX_j)$ obliga a $I>0$. En particular $m_j>0$.

Sea $y_j=Q_j U_j$. Con $A_{n_j}=X_j Q_j$ e $Y_i=w_i y_j$ dentro del tramo, se tiene (4). En efecto, la identidad de la adjunta en dimensión dos da
$$
 X'Q_{j+1}=XQ_j+s_j y_j y_j^\top .
$$
En el interior se define $A_{i+1}=A_i+Y_iY_i^\top$. La adjunta aplicada a $y_j$ permanece constante en el tramo y vale $I U_j$, de modo que el determinante aumenta en $I h_i$. Además $A_{i+1}Z_i=C_{i+1}Y_i$ y $A_{i+1}Z_{i+1}=C_{i+1}Y_{i+1}$. Aplicando $A_{i+1}$ a la ley de residuos se obtiene la última condición de (4).

**Por qué hay un denominador común.** La división por $s_j$ en la fórmula de $E_j$ impide inferir este hecho directamente. En la frontera anterior al tramo $j$ se tiene
$$
 U_j=\alpha U_{j-1}+X R,\qquad h=\alpha^2 g+X r
$$
con $\alpha,R,r$ de denominadores acotados. Basta tomar $\alpha=a_{n_j-1} w_{n_j-1}/w_{n_j}$ y usar las congruencias para $Z_i$ y $h_i$. Definamos $\theta_j=(t_j-\alpha g)/(b X)$. Por la matriz de $Q_j$,
$$
 \begin{aligned}
 y_{j-1}&=\frac{J(t_j U_{j-1}-g U_j)}{b X}
        =\theta_j J U_{j-1}-(g/b)J R,\\
 y_j&=\frac{J(h U_{j-1}-t_j U_j)}{b X}
        =-\theta_j J U_j+\frac{J(r U_{j-1}-\alpha g R)}{b}.
 \end{aligned}
$$
Aquí usamos que $Q_j U_{j-1}=Q_{j-1}U_{j-1}$. Comparando la segunda expresión con la primera de la frontera siguiente, $(\theta_j+\theta_{j+1})JU_j$ tiene denominador acotado. Como $U_j$ es primitivo, también lo tiene $\theta_j+\theta_{j+1}$. Un múltiplo común de esos denominadores y del denominador de un valor inicial de $\theta$ sirve para toda la sucesión por inducción. Las fórmulas dan así un denominador común para los $Y_i$.

## 7. El divisor común

Para cualquier índice $i$ donde cambie la dirección escribamos $B=[Z_i,Z_{i+1}]/C_{i+1}$, entero no nulo acotado. Elegimos un entero $v>0$ que elimine los denominadores de los $Y_i$ y de $I$. Definimos $z=v Y_i^\top Z_{i+1}$. Por (4),
$$
 z\equiv v a_i h_i\pmod{C_{i+1}},\qquad
 v^2 h_i h_{i+1}-z^2=C_{i+1}\cdot v^2 I B^2 .
$$
En efecto, la matriz de productos entre las columnas $(Y_i,Y_{i+1})$ y $(Z_i,Z_{i+1})$ es la matriz de la forma $A_{i+1}/C_{i+1}$ aplicada a las dos columnas $Z$. Sus entradas diagonales son $h_i,h_{i+1}$ y su determinante es $I B^2 C_{i+1}$.

Si $z=v a_i h_i-kC_{i+1}$ y $h_{i+1}=a_i^2 h_i-f C_{i+1}$, el cociente de ese determinante escalado es
$$
 v^2 I B^2=h_i(2v a_i k-v^2 f)-C_{i+1}k^2 .
$$
Está acotado, es no nulo y divisible por $G_i$. Hay infinitos cambios de dirección y $G_i\mid G_{i+1}$. Por tanto $G_i$ se estabiliza. El [lema aritmético en Lean](../lean/Erdos243/Intervals.lean) permite cualquier familia de cocientes enteros no nulos acotados en una subsucesión. Una vez dividido por el valor estable, $a_i$ es coprimo con $D_i/G_i$ en la cola, ya que un factor común dividiría los dos estados reducidos siguientes. Esto da la coprimalidad dos a dos.

## 8. Cuánto pueden crecer los saltos

Sean $M_j\ge N_j>0$ los autovalores de $Q_j$. Ambos tienden a cero y $M_j$ es no creciente por (12). Como $U_{j-1},U_j$ tienen normas comparables a $\sqrt{X_j}$ y determinante comparable a $X_j$ en magnitud,
$$
 M_j\asymp\frac{m_{j-1}+m_j}{X_j},\qquad
 M_j N_j=I/X_j .
$$
Por (2), $\delta_j=\sup_{r\ge j}\max(s_r,s_{r+1})\sqrt{M_r}$ tiende a cero.

Agrupemos los sumandos de (12) por pares desde $j$. Para cada primer índice $r$ de un par, la matriz de ese par tiene autovalor menor al menos una constante positiva por su traza dividida por $\max(s_r,s_{r+1})$. En efecto, cada sumando es de rango uno con traza comparable con $s_r/X_r$ o $s_{r+1}/X_r$ y las direcciones forman un ángulo de seno separado de cero. Para $M_r\ge M_j/2$ el máximo de los dos $s$ es a lo sumo $\sqrt{2}\delta_j/\sqrt{M_j}$.

Sumemos pares hasta el primer extremo $r+2$ donde $M_{r+2}<M_j/2$. Este extremo existe porque $M_r\to0$. La traza de toda la suma es al menos $M_j/2$, evaluando en una dirección principal de $Q_j$. El autovalor menor de una suma de matrices simétricas es al menos la suma de sus autovalores menores. Por tanto
$$
 N_j\gg M_j^{3/2}/\delta_j,\qquad
 M_j^{5/2}\ll\delta_j/X_j,\qquad M_j=o(X_j^{-2/5}).
$$
Ahora $X_j N_j\ll m_j\ll X_j M_j$ y $X_j N_j=I/M_j$. Usando (1) resulta $h_i/C_i^{2/5}\to+\infty$ y $h_i/C_i^{3/5}\to0$. El teorema del valor medio aplicado a $C_i^{3/5}$ y $C_i^{2/5}$, seguido de una suma de incrementos, da (3).

Si $\ell_j\asymp\ell_{j+1}$, los autovalores de cada par son comparables entre sí sin pérdida. Sumando hasta infinito resulta $M_j\asymp N_j\asymp X_j^{-1/2}$. Así $h_i\asymp\sqrt{C_i}$, $C_i\asymp i^2$ y $\|y_j\|\ll1$. Los denominadores acotados del apartado 6 dan la finitud del conjunto de $Y_i$.

**Límite del resultado.** El apartado 3 es incondicional en las longitudes. En el apartado 5 se usa (2) para identificar las raíces y sus signos. La hipótesis de las dos columnas interviene desde el inicio. La existencia de una trayectoria infinita de (4) que proceda de una suma racional sin recurrencia sigue sin decidirse.
