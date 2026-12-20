# Separación de dos sucesiones y reconstrucción del término anterior

[Problema 243](../README.es.md) · [Factores nuevos](erdos-243-factores.md) · [Normalización](../normalization.es.md) · [Lean sobre las cuárticas](../lean/Erdos243/Backward.lean) · [Lean sobre las colas](../lean/Erdos243/Separation.lean) · [Cálculos](../checks/verificar-243-separacion.py)

**Borrador de investigación pendiente de revisión independiente.** El argumento de separación usa una estimación efectiva para ecuaciones hiperelípticas. Los resultados valen bajo las hipótesis originales. No se presupone que ninguna de las dos sucesiones termine siguiendo la recurrencia de Sylvester.

## 1. Enunciados

Sea $a$ una sucesión estrictamente creciente de enteros positivos con $a_{i+1}/a_i^2\to1$ y suma racional de recíprocos. Ponemos
$$
 x_i=\sum_{j\ge i}\frac1{a_j},\qquad T_i=1/x_i,\qquad
 d_i=a_i-T_i,\qquad \kappa=\frac{\log 2}{12800}.
$$
Para un racional $z$ usamos $H(z)=\max(|\operatorname{num}z|,\operatorname{den}z)$ con la fracción reducida y denominador positivo. Escribimos $h=\log H$ y $N(z)=|\operatorname{num}z|$.

**Teorema A.** Sea $b$ otra sucesión que cumple las mismas hipótesis. Fijemos $0<\theta<\kappa$. Para $n,m$ suficientemente grandes, una relación
$$
 \lambda b_m=\mu a_n+\nu,\qquad
 \lambda,\mu,\nu\in\mathbb Z,\quad \lambda\mu\ne0,\quad
 \max(|\lambda|,|\mu|,|\nu|)\le \exp(\theta\min(n,m))
 \tag{1}
$$
obliga a que $b_{m+j}=a_{n+j}$ para todo $j\ge0$. Por tanto $\lambda=\mu$ y $\nu=0$.

En particular, si las dos sucesiones no comparten ninguna cola, para todo $n,m$ suficientemente grandes se cumple
$$
 |a_n-b_m|>e^{\theta\min(n,m)},\qquad
 \frac{\max(a_n,b_m)}{\gcd(a_n,b_m)}>e^{\theta\min(n,m)}.
$$
Para parejas de tamaño comparable el factor exponencial en el índice se puede tomar igual a una potencia de $\log a_n$ de exponente cualquiera menor que $1/12800$. En el caso de la diferencia absoluta, basta también comparar las constantes de crecimiento si son distintas tras cualquier desplazamiento.

**Teorema B.** Para el mismo rango de $\theta$ y todo $n$ suficientemente grande, la única descomposición $x_n=y+z$ en dos racionales no nulos, salvo su orden, con
$$
 N(y)N(z)\max\left(1,\frac{x_n}{|yz|}\right)\le e^{\theta n}
 \tag{2}
$$
es $x_n=x_{n-1}-1/a_{n-1}$.

En particular, si $b$ es un entero positivo y $b^2 x_n\le K$ para una constante fija $K$, el numerador reducido de $x_n+1/b$ supera $e^{\theta n}$ salvo para $b=a_{n-1}$. Para aplicar (2) se aumenta $\theta$ un poco sin llegar a $\kappa$, pues el máximo en (2) no supera $\max(1,K)$. En la escala de la raíz cuadrada del inverso de la cola, el denominador precedente se reconoce así por el tamaño excepcionalmente pequeño del numerador.

## 2. Datos enteros y ecuación cuadrática

Sea $q$ el denominador de la suma total. Los números
$$
 D_i=q\prod_{j<i}a_j,\qquad C_i=D_i x_i
$$
son enteros positivos, con
$$
 C_{i+1}+D_i=a_i C_i,\qquad D_{i+1}=a_iD_i,\qquad
 d_i=\frac{C_{i+1}}{C_i},\qquad T_{i+1}=T_i+\frac{T_i^2}{d_i}.
 \tag{3}
$$
Por [el argumento de las colas](../README.es.md), $d_i\to1$, $\log C_i=o(i)$ y $\log a_i=\alpha 2^i+o(1)$ con $\alpha>0$. Para esta última fórmula se suma la serie de diferencias de $2^{-i}\log a_i$ y se estima su resto usando $\log(a_{i+1}/a_i^2)=o(1)$. La positividad se deduce de $a_{i+1}\ge a_i^2/2$ finalmente.

Reducimos las fracciones con $G_i=\gcd(C_i,D_i)$, $p_i=C_i/G_i$, $v_i=D_i/G_i$. Como $G_i\mid G_{i+1}$ podemos poner $k_i=G_{i+1}/G_i$ y $q_i=C_{i+1}/G_i=k_i p_{i+1}$. En particular,
$$
 q_i+v_i=a_i p_i,\qquad k_i v_{i+1}=a_i v_i,\qquad
 \gcd(p_i,v_i)=1,\qquad d_i=q_i/p_i.
 \tag{4}
$$
Hay $o(n)$ índices $i<n$ con $k_i>1$, pues el producto de todos los $k_i$ en ese intervalo está acotado por $C_n=\exp(o(n))$.

## 3. La única clase cuadrática pequeña

La idea es acotar el desplazamiento de una expresión lineal en $T_n$ que se convierte en cuadrado. Cuando se comparan dos sucesiones, una cota en cada sentido fuerza la igualdad.

**Lema.** Sean $U,V,B$ enteros, $V\ne0$, $B\ne0$. Supongamos
$$
 B(4V T_n+U)\ \text{es un cuadrado racional},\qquad
 \log\max(1,|U|,|V|,|B|)\le\theta n,\qquad \theta<\kappa.
 \tag{6}
$$
Desde cierto índice, uniformemente en esos enteros,
$$
 U/V\le d_{n-1}.
$$
Si además $U,V$ son coprimos, la conclusión se refuerza a $U/V=d_{n-1}$. Se permiten signos y $U=0$. El valor de igualdad se explica por la identidad
$$
 4 T_n+d_{n-1}=(2T_{n-1}+d_{n-1})^2/d_{n-1}.
 \tag{5}
$$

**Prueba.** Sean $A=C_{n-3}$, $c=C_{n-2}$, $e=C_{n-1}$, $f=C_n$. Se tiene $2cf>e^2$ para $n$ grande, pues $cf/e^2\to1$. Pongamos
$$
 Z(X)=X(cX-e),\qquad
 F(X)=4V Z(X)(Z(X)+f)+U e f .
$$
En $X=a_{n-2}$, $Z(X)=D_{n-1}$ y $F(X)=ef(4V T_n+U)$ por (3). La altura de los coeficientes de $F$ tiene logaritmo $\le\theta n+o(n)$. El producto $Bef F(a_{n-2})$ es un cuadrado racional entero. Si el valor de $F$ es no nulo, el producto de los primos con exponente impar en él divide a $|Bef|$. Por tanto podemos escribir $F(a_{n-2})=b y^2$ con $b,y$ enteros, $b\ne0$, $\log|b|\le\theta n+o(n)$. Para el valor cero se toma $b=1$.

Usamos [Bérczes, Evertse y Győry, teorema 2.2, fórmula (2.6)](https://arxiv.org/html/1301.7168), sobre $\mathbb Q$ con solo la plaza infinita, como en la [nota de factores](erdos-243-factores.md). Para cualquier cuártica entera $P$ sin raíces múltiples y una solución entera $P(x)=b y^2$ con $b\ne0$, resulta
$$
 \log\max(1,|x|)\le16^{212\cdot4^4}
 \max(1,\|P\|_\infty,|b|)^{12800}.
 \tag{7}
$$
Si $F$ no tuviera raíces múltiples, al tomar logaritmos se obtendría $n\log2+O(1)\le12800\theta n+o(n)$, imposible.

Como $F'=4V(2cX-e)(2Z+f)$, una raíz múltiple con $2Z+f=0$ implica $Ue=Vf$. La otra posibilidad es $2cX=e$. En este caso $Z=-e^2/(4c)$ y necesariamente
$$
 4Uc^2 f=V(4cef-e^3),\qquad
 \frac fe-\frac UV=\frac{(2cf-e^2)^2}{4c^2ef}\ge0 .
 \tag{8}
$$
Esto prueba la desigualdad en todos los casos.

**Refuerzo para una fracción reducida.** Supongamos que $U,V$ son coprimos y se da (8). Como $U/V$ está expresado en términos de $c,e,f$ de tamaño $\exp(o(n))$, se tiene $\log|V|=o(n)$.

La cuártica inicial tiene ahora un factor cuadrado. Retrocedemos un paso más. Para $Y=a_{n-3}$ y $J(Y)=Y(AY-c)$ se tiene $J(Y)=D_{n-2}$ y $Z(a_{n-2})=J(Y)(J(Y)+e)/c$. Usando (8),
$$
 4c^2 F(a_{n-2})=V(2J(Y)+e)^2\,P(Y),\qquad
 P(Y)=(2J(Y)+e)^2+4cf-2e^2 .
 \tag{9}
$$
El factor $2J(Y)+e$ es positivo. Así, $BefV P(Y)$ es un cuadrado racional. El coeficiente libre de cuadrados de $P(Y)$ tiene tamaño logarítmico $\le\theta n+o(n)$ porque $\log|V|=o(n)$. El polinomio $P$ carece de raíces múltiples. Su derivada es $4(2J+e)(2AY-c)$ y en el primer conjunto de ceros vale $4cf-2e^2>0$. En el otro, $Y=c/(2A)$ es real y $P(Y)>0$. Se aplica (7) con $x=a_{n-3}$ y se obtiene la misma contradicción. Esto demuestra el refuerzo del lema.

## 4. Descomposiciones de una cola

Dados $y+z=x_n$, pongamos $r=-x_n/(yz)=-1/y-1/z$. La altura $H(r)$ no supera el lado izquierdo de (2), pues el denominador reducido divide a $N(y)N(z)$. Escribiendo $r=U/V$ en forma reducida, se tiene
$$
 U(4V T_n+U)=V^2(1/y-1/z)^2.
$$
Aplicamos el lema con $B=U$, usando que $U,V$ son coprimos. Entonces $r=d_{n-1}$. La suma $y+z$ y el producto $yz=-x_n/d_{n-1}$ están determinados. La pareja $x_{n-1},-1/a_{n-1}$ los satisface por (3) y por ello es la única. Para esa pareja el lado izquierdo de (2) vale $p_{n-1}\max(1,d_{n-1})=\exp(o(n))$. Queda demostrado B.

## 5. Una relación lineal retrocede paso a paso

Suponemos ahora que hay infinitas parejas con $\min(n,m)\to\infty$ que cumplen (1) y no comparten la cola indicada. Como $\log a_n\sim\alpha 2^n$ y $\log b_m\sim\alpha'2^m$, la relación implica $|m-n|=O(1)$. Pasando a una subsucesión fijamos $m-n=l$. Escribimos las cantidades de la segunda sucesión con prima y el mismo índice $i$ para su posición $i+l$. Así $T'_i=b_{i+l}-d'_i$.

Escojamos $\rho$ con $\theta/\kappa<\rho<1$. En $\rho n\le i\le n$ todas las alturas logarítmicas de $p_i,q_i,d_i$ y sus versiones con prima son $o(n)$ uniformemente. Empezamos con
$$
 T'_n=s_n T_n+u_n,\qquad s_n=\mu/\lambda>0,\quad
 u_n=s_n d_n+\nu/\lambda-d'_n.
$$
Para un par de racionales $(s,u)$ denotemos por $h_*(s,u)$ el logaritmo del menor máximo de valores absolutos de enteros $P,Q,R$ con $s=P/R$, $u=Q/R$, $R>0$. Al inicio $h_*(s_n,u_n)\le\theta n+o(n)$.

Dada la relación en $i$, con $s_i=P/R$, $u_i=Q/R$, sea $d'_{i-1}=g/h$ con $g,h>0$. Por (3),
$$
 4Ph T_i+4Qh+Rg=Rh(4T'_i+d'_{i-1})
 =\frac{R h^2}{g}(2T'_{i-1}+d'_{i-1})^2 .
$$
Para aplicar el lema tomamos
$$
 V=Ph,\qquad U=4Qh+Rg,\qquad B=Rg .
$$
Estos tres enteros tienen altura logarítmica a lo sumo $h_*(s_i,u_i)+o(n)$. Por la parte unilateral del lema queda
$$
 4u_i+d'_{i-1}\le s_i d_{i-1}.
 \tag{10}
$$
En sentido inverso tenemos $T_i=(R/P)T'_i-Q/P$. Los enteros del par inverso tienen el mismo máximo. Al intercambiar las sucesiones, la desigualdad (10) se convierte en $-4u_i+s_i d_{i-1}\le d'_{i-1}$. Así $4u_i+d'_{i-1}=s_i d_{i-1}$.

Al completar cuadrados en (3), la relación retrocede a
$$
 \begin{aligned}
 T'_{i-1}&=s_{i-1}T_{i-1}+u_{i-1},\\
 s_{i-1}^2&=s_i\,d'_{i-1}/d_{i-1},\qquad
 u_{i-1}=(s_{i-1}d_{i-1}-d'_{i-1})/2 .
 \end{aligned}\tag{11}
$$
Se toma la raíz positiva, que es racional porque es el cociente de $2T'_{i-1}+d'_{i-1}$ por $2T_{i-1}+d_{i-1}$. En particular
$$
 h(s_{i-1})\le\tfrac12 h(s_i)+o(n),\qquad
 h_*(s_{i-1},u_{i-1})\le h(s_{i-1})+o(n).
$$
La suma de los errores uniformes con pesos $1,1/2,1/4,\ldots$ es $o(n)$. Por inducción se mantiene $h_*(s_i,u_i)\le\theta n+o(n)$ uniformemente. El uso del lema es legítimo en cada $i\ge\rho n$, tomando un exponente fijo entre $\theta/\rho$ y $\kappa$. Esto justifica el retroceso en todo el intervalo, también si se razona tomando el primer paso en que fallase.

## 6. El desplazamiento es cero

De (11) y la compatibilidad de las ecuaciones cuadráticas se obtiene
$$
 u_{i+1}=u_i+u_i^2/d'_i .
$$
La relación inversa tiene desplazamiento $-u_i/s_i$ y obedece a la misma regla con $d_i$. Definamos
$$
 Z_i=p'_i u_i,\qquad W_i=-p_i u_i/s_i,\qquad L_i=s_i p'_i/p_i.
$$
Por (4),
$$
 Z_{i+1}=\frac{Z_i(Z_i+q'_i)}{p'_i k'_i},\qquad
 W_{i+1}=\frac{W_i(W_i+q_i)}{p_i k_i}.
 \tag{12}
$$
El denominador reducido de cada término al cuadrado divide al del siguiente. En efecto, si $Z_i=r/t$ en forma reducida, $r(r+q'_i t)$ es coprimo con $t$. Las alturas logarítmicas están acotadas por $O(n)$, por lo que ambos valores son enteros en todo el intervalo salvo a lo sumo sus últimos $O(\log n)$ índices.

En ese intervalo interior se cumplen
$$
 L_i v_i=v'_i-Z_i,\qquad L_i q_i=q'_i+2Z_i.
$$
El denominador de $L_i$ divide a $\gcd(v_i,q_i)=\gcd(v_i,a_i)$, que divide a $k_i$. Para la última divisibilidad, si $g=\gcd(v_i,a_i)$, entonces $g\mid q_i=k_i p_{i+1}$ y $g^2\mid a_i v_i=k_i v_{i+1}$. Como $p_{i+1},v_{i+1}$ son coprimos, $g\mid k_i$. Simétricamente el numerador de $L_i$ divide a $k'_i$ usando $W_i$. Así $L_i=1$ cuando ambos $k$ son uno.

Por (4), solo hay $o(n)$ posiciones con alguna cancelación. Quedan dos posiciones consecutivas $i,i+1$ del intervalo interior con $L_i=L_{i+1}=1$ y sin cancelaciones. Entonces $s_i=p_i/p'_i$ y $s_{i+1}=p_{i+1}/p'_{i+1}$. Sustituyendo en $s_{i+1}=s_i^2 d_i/d'_i$ y usando $k_i=k'_i=1$ da $s_i=1$.

Finalmente, $b_{i+l}-a_i=(d'_i-d_i)/2$ es entero y tiende a cero. Es cero para $n$ suficientemente grande, así que también $d_i=d'_i$ y $T_i=T'_i$. La igualdad se propaga hacia delante. En cada paso posterior los dos denominadores enteros difieren en $d'_j-d_j$, de módulo menor que uno, y al restar el mismo recíproco quedan colas iguales. Esto contradice la elección de las parejas. Queda demostrado A.

## 7. Qué verifica Lean

[Backward.lean](../lean/Erdos243/Backward.lean) verifica las alternativas algebraicas de raíz múltiple a partir de las expresiones de $F,F'$ y $P,P'$, la factorización (9), la identidad de la descomposición en dos racionales, el retroceso (11) a partir de las dos desigualdades y el crecimiento de los denominadores en (12).

[Separation.lean](../lean/Erdos243/Separation.lean) verifica el siguiente enunciado finito, que da el paso final del argumento de A. Reindexamos un intervalo desde cero. Supongamos que en los pasos $0\le i<N$ se tienen las relaciones afines, las ecuaciones centradas (11), la evolución de $u_i$ y $s_i>0$. Supongamos también $|d_i-d'_i|<1$ para todo $i\ge0$. Si $2m+L\le N$ y
$$
 G_{2m}G'_{2m}<2^m,\qquad
 \max(\operatorname{den} Z_N,\operatorname{den} W_N)<2^{2^L},
$$
las dos sucesiones coinciden desde $2m$. Para el intervalo del apartado 5 se pueden tomar $m=\lfloor N/4\rfloor$ y $L=\lfloor N/2\rfloor$. La cota externa (7), las estimaciones asintóticas de altura y la deducción completa de los dos teoremas están en papel.

## 8. Alcance

La separación compara dos sucesiones con sumas racionales, o dos formas de descomponer la misma cola. Para decidir la conjetura mediante esta vía haría falta, por ejemplo, construir una segunda sucesión con suma racional y suficientes coincidencias lineales con una hipotética excepción. Una modificación finita como la de la [normalización](../normalization.es.md) siempre conserva la cola y por sí sola no produce esa contradicción.
