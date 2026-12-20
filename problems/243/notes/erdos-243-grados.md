# El grado algebraico de las inversiones reales

[Problema 243](../README.es.md) · [Inversiones racionales](erdos-243-inversion.md) · [Comprobaciones exactas](../checks/verificar-243-grados.py)

**Borrador de investigación pendiente de revisión independiente.** La demostración del teorema principal está en papel. [Lean](../lean/Erdos243/Inverse.lean) verifica la congruencia del apartado 7 y el argumento aritmético del apartado 6. El resultado para la tasa $1+1/n+o(1/n)$ es una condición necesaria para un contraejemplo en ese régimen. No excluye raíces de grado alto.

## 1. Resultado

Sean $h_0,\ldots,h_{2m}$ enteros entre $1$ y $H$, con $z_0=0$ y $z_{i+1}=z_i+h_i$. Una inversión de la columna $j$ es una solución de
$$
 Y_{j,j}=h_j,\qquad
 Y_{i,j}(Y_{i,j}+z_j-z_{i+1})=(z_j-z_i)Y_{i+1,j}
 \qquad(0\le i<j). \tag{1}
$$
Todos los valores son enteros algebraicos por las ecuaciones mónicas en orden inverso. La columna está determinada por $Y_{0,j}$, que nunca se anula. Siempre hay una solución real positiva, eligiendo la raíz positiva en cada paso. Llamamos $d_j$ al mínimo grado sobre $\mathbb Q$ de $Y_{0,j}$ entre todas las soluciones reales. Si $d_j=1$, toda la columna es entera.

**Teorema.** Sean $\xi>0$, $\beta\ge0$ y $2\xi+3\beta<\kappa<1/3$. Supongamos
$$
 \log H\le m^\xi,\qquad
 \#\{m\le j\le 2m : d_j\le m^\beta\}>8m^{3\kappa}. \tag{2}
$$
Para todo $\delta>0$ con $2\kappa+\xi+\delta<1$, si $m$ es suficientemente grande hay un intervalo de saltos constantes de longitud $\gg m^{1-\xi-\delta}$ dentro de $[m/4,m/2]$. Si además $\max h_i/\min h_i$ está acotado por una constante fija, la longitud es al menos $m/8$ para $m$ grande.

En el caso de las columnas racionales, cualquier potencia $(\log(2H))^{6+\eta}$ con $\eta>0$ basta como umbral asintótico para $m$, si una proporción positiva de las columnas indicadas es racional. El [lema anterior](erdos-243-inversion.md) necesita solo **tres** columnas concretas a cambio de una longitud del orden de $H^{3/4}$. Aquí se utiliza un conjunto más grande de columnas y se admiten grados crecientes.

**Aplicación a tasas regulares con error $o(1/n)$.** Supongamos que los enteros positivos crecientes $a_n$ cumplen
$$
 \frac{a_n^2}{a_{n+1}}=1+\frac{\lambda}{n}+o(1/n),\qquad
 \lambda\ge1,\qquad \sum_n\frac1{a_n}\in\mathbb Q. \tag{3}
$$
En las colas enteras $C_n$ definidas en el apartado 7 tomamos $h_i=C_{m+i+1}-C_{m+i}$. Para todo $\beta\in[0,1/9)$ y todo $\eta>0$ se obtiene
$$
 \#\{m\le j\le 2m:d_j\le m^\beta\}\ll_{\beta,\eta} m^{9\beta+\eta}. \tag{4}
$$
Si $\lambda>1$, vale para todo $m$ suficientemente grande. Si $\lambda=1$, vale a lo largo de una sucesión de $m$ que tiende a infinito. Cada una de esas columnas tiene solución módulo $C_{m+j}$ por construcción. La cota (4) se refiere al grado de los valores reales. No se afirma que toda solución modular provenga de una solución racional.

## 2. Muchas filas en las que los pasos son pequeños

Trabajamos con las columnas contadas en (2). Fijemos para cada una una solución real del grado permitido. Todas las conjugadas de sus entradas están acotadas en valor absoluto por $4mH$. En efecto, los desplazamientos en (1) son a lo sumo $2mH$. Si un valor anterior tuviera módulo mayor que $4mH$, el siguiente lo tendría aún mayor, imposible al llegar a la diagonal.

Para $m/4\le i\le m/2$ las entradas reales elegidas cumplen la cota más fuerte
$$
 |Y_{i,j}|\le 4(z_j-z_i)/m. \tag{5}
$$
Para verlo, pongamos $x_r=Y_{j-r,j}$ y $S_r=z_j-z_{j-r}$. Si $x_r>0$, todas las entradas desde $x_0$ hasta $x_r$ son positivas y están en $[1,H]$. En cada paso positivo $x_l$ está entre $x_{l-1}$ y $h_{j-l}$. Como
$$
 \frac{S_r}{x_r}=\sum_{l=1}^r\frac{x_l}{x_{l-1}}
 \ge r+\log(x_r/x_0)\ge r-\log H,
$$
sale (5). Si $x_r<0$, todos los pasos restantes hasta $Y_{0,j}$ han de ser negativos. Para $w_l=|x_l|/S_l$ en esa parte, $1/w_{l-1}\ge1/w_l+1$ por (1), de modo que $S_r/|x_r|\ge i$. Véase también la [prueba de las cotas reales](erdos-243-inversion.md).

Llamemos buena a una fila del cuarto central indicado si $h_i/(z_m-z_i)\le m^{-\delta}$. La suma de esos cocientes sobre todas las filas del cuarto es $O(\log(2H))$, por
$$
 \frac{h_i}{z_m-z_i}\le\log\frac{z_m-z_i}{z_m-z_{i+1}}.
$$
Hay $O(m^{\xi+\delta})$ filas malas. Existe por tanto un intervalo $J$ de filas buenas consecutivas de longitud $\gg m^{1-\xi-\delta}$. Si los saltos son comparables, todas las filas de ese cuarto son buenas para $m$ grande. En ambos casos $|J|/m^{2\kappa}\to\infty$.

## 3. Una curva de grado bajo en cada fila

Tomemos
$$
 L=\lfloor\kappa\log_2 m\rfloor,\quad D=2^L,\quad
 l=\lfloor L/2\rfloor,\quad N=\binom L l\ge D/(L+1).
$$
Descartamos las últimas $L$ filas de $J$ como posibles inicios de ventana. Para cada inicio $i$ restante mostraremos que los puntos $(z_j,Y_{i,j})$ de todas las columnas elegidas están en una sola curva polinómica no nula de grado total a lo sumo $D$. Puede ser reducible. La curva puede cambiar con $i$.

Escribimos $X=z_j$, $y=Y_{i,j}$, $S=X-z_i$ y $B=\max_{0\le r<L}h_{i+r}$. Tomamos $t=y/S$ y $v=B/S$. Por (5) y por las filas buenas,
$$
 |t|\le4/m,\qquad 0<v\le m^{-\delta}.
$$
En efecto $z_m-z_{i+r}\le S$. La ecuación (1) da $Y_{i+r,j}=y F_r(t,v)$, con
$$
 F_0=1,\qquad
 F_{r+1}=F_r\left(1+\frac{tF_r-(h_{i+r}/B)v}
                         {1-((z_{i+r}-z_i)/B)v}\right).
$$
En el bidisco complejo $|t|,|v|\le1/(32L)$ las funciones son holomorfas y $|F_r|\le 2$ para $0\le r<L$. En efecto $0\le(z_{i+r}-z_i)/B\le L$ y, mientras $|F_r|\le2$, el factor tiene módulo a lo sumo $1+3/(31L)$. El producto de $L$ cotas así es menor que $2$.

Para cada subconjunto $A\subseteq\{0,\ldots,L-1\}$ de tamaño $l$ ponemos $F_A=\prod_{r\in A}F_r$. Por la estimación de Cauchy, el coeficiente de $t^a v^b$ en $F_A$ tiene valor absoluto a lo sumo $2^l(32L)^{a+b}$. Son coeficientes reales. Elegiremos enteros $c_A$ no todos nulos que hagan simultáneamente muy pequeños los primeros coeficientes de $\sum c_A F_A$. Es importante que los mismos enteros sirvan para todas las columnas.

Pongamos
$$
 T=\left\lceil m^{\xi+\beta}(\log m)^4\right\rceil,\qquad
 M=\left\lceil\exp\big(m^\xi(\log m)^2\big)\right\rceil.
$$
Para coeficientes entre $0$ y $M$ las sumas de cada coordenada con $a+b<T$ tienen módulo a lo sumo $NM 2^l(32L)^T$. Dividimos cada intervalo de valores en cajas de longitud $e^{-T}$. El logaritmo del número total de cajas es $O(T^3\log m)$, pues hay $O(T^2)$ coordenadas. El logaritmo del número de elecciones es
$$
 N\log(M+1)\gg m^{\kappa+\xi}\log m\gg T^3\log m
$$
con cociente final que tiende a infinito por $\kappa>2\xi+3\beta$. Restando dos elecciones en la misma caja obtenemos $|c_A|\le M$ con los coeficientes de grado menor que $T$ acotados por $e^{-T}$ en magnitud.

Al evaluar en cada columna elegida, la contribución de los grados mayores o iguales a $T$ es a lo sumo
$$
 NM 2^l\sum_{b\ge T}(b+1)(128L m^{-\delta})^b\le e^{-T}
$$
para $m$ grande. La de los grados menores es a lo sumo $O(T^2)e^{-T}$. En consecuencia el entero algebraico
$$
 W_j=\sum_A c_A\prod_{r\in A}Y_{i+r,j}
     =y^l\sum_A c_A F_A(t,v)
$$
tiene valor real de módulo $\le e^{-T/2}$. Sus conjugados tienen módulo a lo sumo $NM(4mH)^l$. El grado es $\le m^\beta$ porque las entradas están en $\mathbb Q(Y_{0,j})$. El logaritmo de la cota para el producto de todos los demás conjugados es $O(m^{\xi+\beta}(\log m)^2)=o(T)$. Un entero algebraico no nulo tiene norma entera no nula. Por tanto $W_j=0$.

Para terminar, tratemos $X,y$ como indeterminadas. La entrada a distancia $r$ en (1) es $P_r(X,y)/Q_r(X)$, con $P_r$ de grado total $\le2^r$ y grado en $y$ exactamente $2^r$, y $Q_r$ no nulo de grado $\le2^r-1$. Se comprueba por inducción sin reducir fracciones. Al multiplicar por $\prod_{r<L} Q_r$ en la expresión de $W_j$ se obtiene un polinomio de grado total $\le D-1$. Los productos correspondientes a distintos subconjuntos tienen grados en $y$ distintos, dados por la suma de diferentes potencias de dos. Por ello el polinomio no es cero. Los denominadores no se anulan en las columnas elegidas. Esto prueba la afirmación.

## 4. Seguir una componente durante muchas filas

En la primera fila disponible $b$ elegimos una componente irreducible sobre $\mathbb C$ que contenga más de $8D^2$ puntos elegidos con abscisas distintas. Existe por (2), pues hay a lo sumo $D$ componentes y $D\le m^\kappa$. No puede ser vertical. Sea $P_b(X,Y)$ su ecuación irreducible. En el cuerpo $\mathbb C(X)[Y]/(P_b)$ llamamos $y_b$ a la clase de $Y$ y definimos
$$
 y_{i+1}=\frac{y_i(y_i+X-z_{i+1})}{X-z_i}. \tag{6}
$$
Sea $P_i(X,Y)$ la ecuación mínima de $y_i$ sobre $\mathbb C(X)$, escrita con coeficientes polinómicos primitivos. Ningún $y_i$ es cero en el cuerpo porque las identidades se especializan en los puntos seleccionados y allí las entradas no se anulan. En efecto, al sustituir las funciones de $X,y_b$ en $P_i$ y eliminar las potencias de los $X-z_r$, el resultado es divisible por $P_b$ por el lema de Gauss. Esto justifica la especialización incluso en puntos singulares.

Afirmamos que $\deg P_i\le D$ en todas las filas disponibles. Si se cumple para $i$, el polinomio $P_{i+1}(X,T)$ divide al resultante en $Y$ de
$$
 P_i(X,Y),\qquad Y(Y+X-z_{i+1})-(X-z_i)T.
$$
El resultante es no nulo porque $T$ es indeterminada, y su grado total es a lo sumo $4D$ por la matriz de Sylvester. Por otra parte, en la fila $i+1$ tenemos una curva de grado $\le D$ del apartado 3. Si $P_{i+1}$ no la dividiera, su resultante con aquella curva sería un polinomio no nulo de $X$ de grado $\le8D^2$ que se anula en más de $8D^2$ abscisas. Es imposible. Por inducción se cumple la afirmación.

## 5. Polos y persistencia de los ceros

Escribamos $d=\deg_Y P_b\le D$. Hay $d$ valores de $y_b$ para una abscisa compleja genérica $X$ y usamos (6) para transportar esos $d$ valores, contando multiplicidades. Las funciones simétricas de los valores en cualquier fila son racionales en $X$. Esto vale aunque algunos valores pasen a ser idénticos.

En este apartado $q$ designa la última fila disponible. Descartemos provisionalmente las últimas $r=\lceil 3\log_2(D+1)\rceil$ filas, de modo que $2^r>D^2$. Para $i\le q-r$ se cumple lo siguiente.

* Las funciones simétricas elementales de orden $l$ de los $d$ valores de $y_i$ son polinomios de grado $\le l$.
* Por tanto todos esos valores se mantienen acotados cerca de cada punto finito y crecen como máximo linealmente en infinito.

Para verlo, junto a cualquier $\zeta\in\mathbb C$, las raíces de $P_{i+r}$ tienen módulo $O(|X-\zeta|^{-D})$ por la cota elemental de raíces. En infinito tienen módulo $O(|X|^D)$. Las constantes pueden depender de estos polinomios. De (6),
$$
 |y_k|\le |X-z_{k+1}|+\sqrt{|X-z_k|\,|y_{k+1}|}.
$$
Retrocediendo $r$ pasos, las cotas son $O(|X-\zeta|^{-D/2^r})$ y $O(|X|^{1+D/2^r})$. Una función simétrica de orden $l\le d$ tiene por ello exponente de polo menor que uno en cada punto finito y menor que $l+1$ en infinito. Como es racional, esto prueba la primera afirmación. La segunda sale del polinomio mónico con esos coeficientes, usando $y_i/X$ en infinito.

A lo sumo $O(D^2)$ de los valores distintos $z_i$ son ceros del coeficiente principal en $Y$ de $P_b$ o de su discriminante. El discriminante no es idénticamente nulo por separabilidad. En los demás puntos hay $d$ ramas holomorfas locales de $y_b$ por el teorema de la función implícita. Las de $y_i$ obtenidas por (6) tienen singularidades removibles en las filas conservadas, por la acotación recién probada.

Sea $q'=q-r$. Para $b<i<q'$ y $z_i$ fuera del conjunto excepcional, al evaluar (6) con el denominador eliminado se ve que cada rama de $y_i$ vale $0$ o $h_i$ en $X=z_i$. Si una de ellas vale cero, también se anula la correspondiente rama de $y_{i-1}$, porque
$$
 h_{i-1} y_i(z_i)=y_{i-1}(z_i)^2.
$$
Entonces $y_i=y_{i-1}(y_{i-1}+X-z_i)/(X-z_{i-1})$ se anula con orden al menos dos. El paso siguiente pierde a lo sumo un orden y ningún denominador posterior vuelve a anularse en $z_i$. Por tanto la misma rama de $y_{q'}$ sigue valiendo cero allí. El producto de sus $d$ valores es un polinomio no nulo de grado $\le d$, así que esto puede ocurrir en a lo sumo $d$ abscisas.

Quedan todas las demás filas interiores salvo $O(D^2)$ excepciones. En cada una de ellas todos los valores de $y_i$ en $z_i$ son $h_i$. La función
$$
 \frac{y_i-h_i}{X-z_i}
$$
tiene ramas acotadas cerca de todo punto finito y en infinito. Sus funciones simétricas elementales son constantes, por racionalidad. En consecuencia la expresión es una constante compleja, pues satisface un polinomio no nulo sobre $\mathbb C$ en un cuerpo. Así, en una fila $k$ a distancia $O(D^2+1)$ del inicio del intervalo,
$$
 y_k=h_k+A_k(X-z_k). \tag{7}
$$

## 6. Una recta obliga a un tramo constante

Insertando (7) en (6) sale $y_{k+1}=(1+A_k)y_k$. Es una recta no idénticamente nula y en $z_{k+1}$ vale $(1+A_k)^2 h_k\ne0$. Como $y_{k+2}$ no tiene polo finito, se sigue que ese valor debe ser $h_{k+1}$. A partir de aquí (7) se propaga sin más excepciones hasta $q'-1$, con
$$
 A_{i+1}=A_i(1+A_i),\qquad h_{i+1}=h_i(1+A_i)^2. \tag{8}
$$

Hay una cota que solo requiere mirar el salto final. Si (8) se cumple durante $N\ge2$ pasos desde $k$ y los saltos son enteros positivos, entonces
$$
 A_k=0\qquad\text{o bien}\qquad h_{k+N}\ge 2^{2^{N-1}}. \tag{9}
$$
La deducción de (9) está [formalizada en Lean](../lean/Erdos243/Inverse.lean) sobre cualquier cuerpo de característica cero. En particular vale para las pendientes complejas de (7).

El número $B=1+A_k$ es racional. En efecto $B^2=h_{k+1}/h_k$ y $(1+B^2-B)^2=h_{k+2}/h_{k+1}$ son racionales, y al restar resulta que $2(1+B^2)B$ es racional. Escribamos $A_{k+i}=p_i/q_i$ en forma reducida con $q_i>0$ y pongamos $b_i=p_i+q_i$. Por (8),
$$
 p_{i+1}=p_i b_i,\qquad q_{i+1}=q_i^2,\qquad
 b_{i+1}=b_i^2-b_iq_i+q_i^2.
$$
No hay cancelación porque $q_i$ es coprimo con $p_i$ y con $b_i$. Por tanto $q_i^2$ divide a $h_{k+i}$ y $b_i^2$ divide a $h_{k+i+1}$.

Si $A_k\ne0$, se tiene $p_0\ne0$ y $b_0\ne0$ por la positividad de $h_{k+1}$. Entonces $b_1\ge3$. Para $q_0\ge2$ se usa $4b_1=3q_0^2+(2p_0+q_0)^2$. Si $q_0=1$, basta observar que $p_0$ es entero distinto de $0,-1$. Además
$$
 \frac{3b_{i+1}}4\ \ge\ \left(\frac{3b_i}4\right)^2
$$
pues $4b_{i+1}=3b_i^2+(2q_i-b_i)^2$. Por inducción $3b_i/4\ge 2^{2^{i-1}}$ para $i\ge1$. Aplicando la divisibilidad por $b_{N-1}^2$ al último salto se obtiene (9).

Aquí $N=q'-1-k$ es comparable a $|J|$. Como $|J|/D^2\to\infty$ y $\log H\le m^\xi$, la segunda alternativa de (9) es imposible. Luego $A_k=0$ y todos los saltos desde $k$ hasta $q'-1$ son iguales. Solo se han perdido $O(D^2+L+\log(D+1))=o(|J|)$ filas en los extremos. Queda demostrado el teorema.

## 7. Aplicación a las colas de Erdős

Si la suma de (3) tiene denominador $q>0$, escribimos
$$
 D_n=q\prod_{k<n}a_k,\qquad C_n=D_n\sum_{k\ge n}\frac1{a_k}.
$$
Los $C_n$ son enteros positivos, $C_{n+1}=a_n C_n-D_n$ y $D_{n+1}=a_nD_n$. Por el crecimiento cuadrático de $a_n$,
$$
 C_{n+1}/C_n=a_n^2/a_{n+1}+O(1/a_n)=1+\lambda/n+o(1/n).
$$
Sumando logaritmos, $C_n=n^{\lambda+o(1)}$ y $C_{\lfloor tn\rfloor}/C_n\to t^\lambda$ uniformemente para $1\le t\le4$. Por tanto $h_i=C_{m+i+1}-C_{m+i}$, $0\le i\le2m$, satisface
$$
 h_i=\big(\lambda(1+i/m)^{\lambda-1}+o(1)\big) C_m/m
$$
uniformemente. Son saltos positivos comparables con $\log H=O_\lambda(\log m)$ para $H=\max h_i$. Además $z_i=C_{m+i}-C_m$ y, módulo $C_{m+j}$, la columna $Y_{i,j}=-D_{m+i}$ satisface (1). Esto se comprueba usando $D_n(D_n+C_{n+1})=C_nD_{n+1}$ y $-D_{m+j}\equiv C_{m+j+1}\equiv h_j$.

Si $\lambda>1$, el perfil estrictamente creciente de los saltos normalizados excluye un tramo constante de longitud $m/8$ en el cuarto central. Para $\lambda=1$ explicamos cómo elegir $m$ con la misma exclusión.

Sea $M_n=C_n/n$. Si estuviera acotado, los saltos serían acotados. El [criterio de Cook](../README.es.md) daría recurrencia y por ello $C_n$ finalmente constante, imposible por la tasa. Así $M_n$ es no acotado. Para cada $s$ grande hay un primo $p\mid D_s$ con $p\ge s/2$. En efecto, si $L_s$ es el mínimo común múltiplo de $q$ y los $a_i$ con $i<s$, $D_s/L_s$ divide a $C_s$. Cada multiplicador $a_i>1$ que no introduce un primo nuevo al menos duplica ese cociente. Como $\log C_s=O(\log s)$, quedan $s-O(\log s)$ primos distintos. También se puede usar el [lema de factores grandes](../lean/Erdos243/SmallPrime.lean).

Tenemos $M_s=s^{o(1)}=o(p)$. Sea $m\ge s$ el primer índice con $M_m\ge p/4$. Como $M_{n+1}/M_n\to1$, se cumple $M_m\sim p/4$. De la estimación uniforme de los saltos resulta $h_i=(1+o(1))p/4$ en todo el intervalo considerado. En particular $0<h_i<p$ y $p=m^{o(1)}$. Un tramo de $p$ pasos iguales visitaría un múltiplo de $p$ entre las alturas de partida, pues el paso es invertible módulo $p$. Como $p$ divide ya a todos los $D_n$ en el intervalo, la altura siguiente también sería múltiplo de $p$. Esto contradice $0<h_i<p$. Así queda excluido un tramo de longitud $m/8$ también en estos intervalos.

Finalmente, dados $\beta<1/9$ no negativo y $\eta>0$, elegimos $\xi>0$ pequeño y $\kappa$ con $2\xi+3\beta<\kappa<1/3$ y $3\kappa<9\beta+\eta$. La contraposición del teorema demuestra (4).

## 8. Qué falta para concluir

La condición (3) permite errores mucho mayores que $o(n^{-\lambda})$ cuando $\lambda>1$, a diferencia de la [tasa regular verificada por EPAD](https://erdosproblemaday.com/submission/gjq7zh). Aquí la conclusión es una restricción sobre las inversiones. Para deducir irracionalidad por este camino habría que demostrar que la solución modular concreta produce suficientes columnas reales de grado bajo o hallar otra obstrucción a la existencia de las columnas de grado alto. El [ejemplo local](erdos-243-local.md) descarta esa inferencia para una sola columna aun si hay soluciones para cada módulo. La [construcción de patrones](erdos-243-patrones.md) da tramos finitos arbitrariamente largos de grado máximo en sucesiones que satisfacen todas las hipótesis originales y terminan siguiendo la recurrencia. Sigue pendiente tratar el régimen de (3) en una misma sucesión infinita.
