# Determinantes de Gram y dos residuos en la escala de la raíz cuadrada

[Problema 243](../README.es.md) · [Cota de rango](../rank.es.md) · [Verificación aritmética finita](../checks/verificar-243-gram.py)

La [extensión a tramos de longitud variable](erdos-243-tramos.md) incluye un lema de propagación en Lean y una demostración que permite intervalos entre cambios de dirección cada vez más largos bajo una cota cuantitativa.

**Nota de trabajo sin revisión independiente.** Las pruebas de esta nota están en papel. El [argumento general del primer menor](../lean/Erdos243/Rank.lean) sí está verificado en Lean.

## 1. Enunciado

Sean $C_i,D_i,a_i$ enteros positivos con
$$
 C_{i+1}=a_i C_i-D_i,\qquad D_{i+1}=a_i D_i,\qquad C_{i+1}/C_i\longrightarrow1.
$$
Escribimos $h_i=C_{i+1}-C_i$, $G_i=\gcd(C_i,D_i)$. Un vector columna $Z_i\in\mathbb Z^r$ satisface la ley de residuos si
$$
 Z_{i+1}=a_i Z_i+C_{i+1}V_i,\qquad V_i\in\mathbb Z^r. \tag{1}
$$
La [construcción con sumas racionales](../rank.es.md) produce esta ley. Un cambio de signo en la definición de $V_i$ carece de efecto.

**Identidad integral.** Para cualesquiera $m<n$ se tiene
$$
 C_m C_n\det\left(\sum_{i=m}^{n-1}\frac{Z_i Z_i^\top}{C_i C_{i+1}}\right)
 \in\mathbb Z_{\ge0}. \tag{2}
$$

**Teorema en el caso límite de dos columnas.** Supongamos que la recurrencia de Sylvester falla, que $r=2$, que $\|Z_i\|=O(\sqrt{C_i})$ y que existe un entero $H$ tal que cada intervalo de $H$ índices suficientemente tardío contiene dos vectores linealmente independientes. Entonces
$$
 h_i\asymp\sqrt{C_i}>0,\qquad C_i\asymp i^2,\qquad G_i\text{ es finalmente constante}. \tag{3}
$$
Las comparaciones son bilaterales con constantes positivas. Hay además una descripción por matrices de tamaño dos. Para cierta constante racional $I>0$, matrices simétricas racionales definidas positivas $A_i$ y vectores $Y_i$ de un conjunto finito de $\mathbb Q^2$, se cumple finalmente
$$
 A_{i+1}=A_i+Y_iY_i^\top,\qquad
 C_i=\det A_i/I,\qquad Z_i=\operatorname{adj}(A_i)Y_i/I,\qquad
 a_iY_i-Y_{i+1}\in A_{i+1}\mathbb Z^2. \tag{4}
$$
En particular, cualquier contraejemplo con dos residuos así tiene multiplicadores $a_i$ finalmente coprimos dos a dos. La [cota de rango](../rank.es.md) ya impide dos columnas independientes en cada cola si ambas tienen norma $o(\sqrt{C_i})$, incluso sin la hipótesis de huecos acotados.

## 2. La identidad integral en cualquier dimensión

En el intervalo $[m,n)$ formemos una matriz tridiagonal $K$ con primera diagonal $C_{m+1}/C_m$, restantes entradas diagonales $a_{i-1}+a_i$ y entradas simétricas adyacentes $-a_{i-1}$ entre $i-1$ e $i$. Como
$$
 C_{i+1}=(a_{i-1}+a_i)C_i-a_{i-1}^2 C_{i-1},
$$
los pivotes de $K$ son $C_{i+1}/C_i$. Así $K$ es definida positiva y $\det K=C_n/C_m$.

Sea $U$ la matriz cuyas filas son $Z_m^\top/C_m$ y, para $i>m$, $(Z_i-a_{i-1}Z_{i-1})^\top/C_i$. Todas las filas salvo la primera son enteras. La eliminación sin normalizar en $K$ transforma las filas de $U$ en $Z_i^\top/C_i$. En efecto, en el paso $i$ se añade la fila anterior ya transformada, multiplicada por $a_{i-1}C_{i-1}/C_i$. Por tanto
$$
 U^\top K^{-1}U=\sum_{i=m}^{n-1}\frac{Z_i Z_i^\top}{C_i C_{i+1}}.
$$
Multipliquemos la primera fila y la primera columna de
$\left(\begin{smallmatrix} K & U\\ U^\top & 0\end{smallmatrix}\right)$ por $C_m$. La matriz resultante es entera. Por complemento de Schur, su determinante es $(-1)^r$ veces la expresión de (2). La no negatividad se sigue de que la matriz de Gram es semidefinida positiva.

## 3. Agrupación de vectores proporcionales

Supondremos en adelante las hipótesis del segundo teorema. Por [la prueba de escape](../lean/Erdos243/State.lean), $C_i\to\infty$ y $h_i\ne0$ finalmente. Trabajaremos en una cola con estas propiedades. No puede aparecer $Z_i=0$ suficientemente tarde, pues (1) y $\|Z_{i+1}\|<C_{i+1}$ propagarían el cero indefinidamente.

Dividimos la cola en bloques maximales consecutivos de vectores proporcionales. Sus longitudes son acotadas por hipótesis. Escribimos $n_j$ para el inicio del bloque $j$ y
$$
 X_j=C_{n_j},\qquad Z_i=w_i U_j\quad(n_j\le i<n_{j+1}),
$$
con $U_j\in\mathbb Z^2$ primitivo, $w_i\in\mathbb Z\setminus\{0\}$. En esta nota $[u,v]$ significa el determinante de las columnas $u,v$.

Si $e=n_{j+1}-1$, entonces $[Z_e,Z_{e+1}]/C_{e+1}=[Z_e,V_e]$ es un entero no nulo acotado. Esto da $\|Z_e\|\asymp\sqrt{C_e}$ y $|w_e|=O(1)$ por divisibilidad. En consecuencia $\|U_j\|\asymp\sqrt{X_j}$ y todos los $w_i$ son acotados, pues en un bloque $C_i/X_j\to1$ uniformemente.

En el interior de un bloque, la primitividad de $U_j$ da $w_{i+1}\equiv a_i w_i\pmod{C_{i+1}}$. Como $h_{i+1}\equiv a_i^2 h_i\pmod{C_{i+1}}$, el entero $w_i^2 h_{i+1}-w_{i+1}^2 h_i$ es múltiplo de $C_{i+1}$ y de tamaño $o(C_{i+1})$. Así, en todos los bloques suficientemente tardíos tenemos
$$
 h_i=m_j w_i^2,\qquad s_j=\sum_{i=n_j}^{n_{j+1}-1}w_i^2,\qquad
 X_{j+1}=X_j+s_j m_j. \tag{5}
$$
Los $s_j$ son enteros positivos acotados. Los $m_j$ son racionales no nulos, de denominadores acotados y $m_j=o(X_j)$. La suma del bloque en (2) es exactamente $s_j U_jU_j^\top/(X_j X_{j+1})$, por telescopado de $1/C_i-1/C_{i+1}$.

En el extremo $e$ de cada bloque, ponemos $\alpha_j=a_e w_e/w_{e+1}$. Entonces
$$
 U_{j+1}=\alpha_j U_j+X_{j+1}R_j,\qquad
 m_{j+1}-\alpha_j^2 m_j=X_{j+1}\rho_j, \tag{6}
$$
con $\alpha_j,R_j,\rho_j$ racionales de denominadores acotados, por (1) y la congruencia de los saltos. En lo sucesivo, decir que una cantidad es múltiplo de $X_j$ con denominador acotado significa que al dividirla por $X_j$ se obtiene un racional de denominador acotado por una constante independiente de $j$.

## 4. De cantidades casi enteras a igualdades

Definimos
$$
 b_j=[U_j,U_{j+1}]/X_{j+1},\qquad L_j=[U_{j-1},U_{j+1}].
$$
Los $b_j=[U_j,R_j]$ pertenecen a un conjunto finito de racionales no nulos y $L_j=O(X_j)$. Abreviamos $b=b_{j-1}$, $c=b_j$, $d=b_{j+1}$, $X=X_j$, $X'=X_{j+1}$, $s=s_j$, $s_-=s_{j-1}$, $s_+=s_{j+1}$.

Aplicando (2) a tres bloques y desarrollando el determinante de tamaño dos como suma de los cuadrados de los menores, obtenemos
$$
 T_j=\frac{L_j^2+(s/s_-)c^2 X_{j-1}X'+(s/s_+)b^2 X X_{j+2}}{XX'}
       \in\frac1{s_-s_+}\mathbb Z. \tag{7}
$$
Es acotado y solo toma un número finito de valores. Además
$$
 \frac{s_+d L_j+s b L_{j+1}}{X'} \tag{8}
$$
tiene denominador acotado. En efecto, por (6),
$$
 L_j=\alpha_j b X+X'[U_{j-1},R_j],\qquad
 L_{j+1}=\alpha_{j+1} c X'+X_{j+2}[U_j,R_{j+1}].
$$
Módulo múltiplos de $X'$ con denominador acotado, la primera expresión vale $-\alpha_j b s m_j$ y la segunda vale $s_+\alpha_j d m_j$. Para esta última se usan $X_{j+2}=X'+s_+m_{j+1}$, (6) y $d=[U_{j+1},R_{j+1}]=\alpha_j[U_j,R_{j+1}]+X'[R_j,R_{j+1}]$. Esto prueba (8).

Por $X_{j+1}/X_j\to1$ y (7) existen $u_j$ elegidos entre un número finito de raíces cuadradas con signo de racionales no negativos tales que, finalmente,
$$
 u_j^2=T_j-(s/s_-)c^2-(s/s_+)b^2,\qquad L_j=u_j X_j+o(X_j).
$$
Tomamos el signo de $L_j$. La expresión que define $u_j^2$ es finalmente no negativa porque toma finitos valores y difiere de $(L_j/X_j)^2$ en $o(1)$.

Por (8) y finitud, $s_+d u_j+s b u_{j+1}$ es finalmente igual a (8). Si $u_j$ es irracional, también lo es $u_{j+1}$, y esa suma debe ser cero. En efecto, si la suma de dos raíces con signo fuera un racional no nulo, dividir la diferencia de sus cuadrados por la suma mostraría que su diferencia es racional. Una sola raíz irracional suficientemente tardía daría entonces
$$
 \frac{L_{j+1}}{s_{j+1} b_j b_{j+1}}
   =-\frac{L_j}{s_j b_{j-1} b_j}
$$
en toda la cola posterior. Esto mantendría $L_j$ acotado, imposible porque los $u_j$ irracionales pertenecen a un conjunto finito que no incluye cero y $X_j\to\infty$. Todos los $u_j$ tardíos son por tanto racionales de denominador acotado.


## 5. Una forma cuadrática que varía en rango uno

Escribimos $L_j=u_j X_j+s_j E_j$, con $E_j=o(X_j)$. Restando de (8) su valor exacto hallado en el apartado anterior y desarrollando (7), se obtiene, con $g=m_{j-1}$, $h=m_j$, $k=m_{j+1}$,
$$
 b E_{j+1}=d(u_j h-E_j),\qquad
 X(b^2 k-c^2 g+2u_j E_j-u_j^2 h)=s(c^2gh-E_j^2). \tag{9}
$$
En particular
$$
 I=\frac{gh-(E_j/c)^2}{b^2 X}
$$
es constante en $j$. Para comprobarlo basta multiplicar la segunda igualdad de (9) por $h$, sustituir la primera y usar $X'=X+sh$. Queda
$$
 b^2\bigl(hk-(E_{j+1}/d)^2\bigr)
    =\frac{X'}X(c^2gh-E_j^2).
$$

Sea $Q_j$ la matriz simétrica racional de la forma bilineal que en la base $(U_{j-1},U_j)$ tiene matriz
$$
 \begin{pmatrix}g&E_j/c\\ E_j/c&h\end{pmatrix}.
$$
Su determinante en coordenadas ordinarias es $I/X_j$ y $Q_j\to0$, pues la matriz de la base tiene entradas $O(\sqrt X)$ y determinante $bX$ con $|b|$ separado de cero. De la identidad en el plano
$$
 b X U_{j+1}=L_j U_j-c X' U_{j-1} \tag{10}
$$
y (9) se obtiene $U_j^\top Q_j U_{j+1}=E_{j+1}/d$. Por consiguiente $Q_{j+1}U_j=Q_j U_j$.

Sea $J(x,y)=(-y,x)$. La diferencia de las dos formas es un múltiplo de $(JU_j)(JU_j)^\top$. Añadir $\lambda(JU_j)(JU_j)^\top$ a $Q_j$ aumenta su determinante en $\lambda U_j^\top Q_j U_j=\lambda h$. Como $h\ne0$, queda
$$
 Q_{j+1}=Q_j-\frac{I s_j}{X_j X_{j+1}}(JU_j)(JU_j)^\top. \tag{11}
$$
Si $I=0$, las formas son constantes y nulas por su límite, contradicción. Si $I\ne0$, al sumar (11) se obtiene
$$
 Q_j/I=\sum_{\ell\ge j}\frac{s_\ell (JU_\ell)(JU_\ell)^\top}{X_\ell X_{\ell+1}}. \tag{12}
$$
El lado derecho es definido positivo, pues dos direcciones consecutivas son independientes. Su determinante es $1/(I X_j)$, de modo que $I>0$. En particular $m_j>0$.

## 6. Crecimiento y finitud de las direcciones

La suma de cada par consecutivo de términos de (12) tiene ambos autovalores comparables con $1/X_\ell$. En efecto, su traza es $O(1/X_\ell)$ y su determinante es comparable con $1/X_\ell^2$, por $[U_\ell,U_{\ell+1}]=b_\ell X_{\ell+1}$. Al agrupar por pares, la comparación de autovalores se conserva en las sumas. Así los dos autovalores de $Q_j$ son comparables entre sí, y su producto $I/X_j$ muestra que ambos son comparables con $X_j^{-1/2}$.

Por tanto $m_j=U_j^\top Q_j U_j\asymp\sqrt{X_j}$, lo que prueba la primera afirmación de (3) por (5). De $h_i/(\sqrt{C_i}+\sqrt{C_{i+1}})\asymp1$ se obtiene $C_i\asymp i^2$.

Definimos $y_j=Q_j U_j$. Estos vectores son acotados. También tienen denominadores acotados, porque (10) se reescribe
$$
 b U_{j+1}=u_j U_j-cU_{j-1}+s_j b c J y_j.
$$
Para verlo, usamos $E_j U_j-c h U_{j-1}=c[U_{j-1},U_j]J y_j$. Luego los $y_j$ pertenecen a un conjunto finito.

Escribamos $B_j=Q_j^{-1}$. La identidad de la adjunta de una matriz de tamaño dos, junto con (11), da
$$
 B_{j+1}=B_j+\frac{s_j}{I}(Jy_j)(Jy_j)^\top.
$$
También se comprueba directamente multiplicando por $Q_{j+1}$ y usando $\det Q_j=I/X_j$. Sea $A_{n_j}=X_j Q_j=I\operatorname{adj}(B_j)$. Entonces
$$
 A_{n_{j+1}}=A_{n_j}+s_j y_j y_j^\top .
$$
En cada bloque ponemos $Y_i=w_i y_j$ y actualizamos $A_{i+1}=A_i+Y_iY_i^\top$. La adjunta de $A_i$ aplicada a $y_j$ permanece constante en el bloque y vale $I U_j$, de modo que $\operatorname{adj}(A_i)Y_i=I Z_i$. El incremento del determinante es $I w_i^2 m_j=I h_i$, probando $\det A_i=I C_i$. Finalmente
$$
 A_{i+1} Z_i=C_{i+1}Y_i,\qquad A_{i+1} Z_{i+1}=C_{i+1}Y_{i+1}.
$$
Al multiplicar (1) por $A_{i+1}$ obtenemos la última condición de (4).

## 7. El divisor común se estabiliza

Para dos apariciones $i<l$ del mismo vector $Y_i=Y_l$,
$$
 h_l-h_i=\frac1I\sum_{k=i}^{l-1}[Y_i,Y_k]^2. \tag{13}
$$
Esto se sigue de $h_i=Y_i^\top\operatorname{adj}(A_i)Y_i/I$ y de la linealidad de la adjunta en tamaño dos. En un número acotado de bloques consecutivos se repite el valor de $Y_{n_j}$ por la finitud del conjunto. Entre esos dos inicios aparece un vector no proporcional al primero, pues $[y_j,y_{j+1}]=I b_j\ne0$. La diferencia de (13) es entonces un entero positivo acotado.

Como $G_i\mid G_{i+1}$ y $G_i$ divide todo salto posterior, debe dividir una diferencia de este tipo. Por ello está acotado y termina siendo constante. Al dividir la cola por esa constante, cada multiplicador $a_i$ es coprimo con el segundo estado reducido, ya que un factor común dividiría ambos estados reducidos siguientes. Se deduce la coprimalidad dos a dos de los multiplicadores. Esto completa la prueba.

## 8. Qué exigiría una construcción inversa

La descripción matricial no produce por sí sola un contraejemplo. En la variante con $A_i,Y_i$ enteros se puede intentar el siguiente proceso. Dados $A,Y,a$, con $A$ definida positiva, elíjase un vector entero $f$ y póngase
$$
 A'=A+YY^\top,\qquad Y'=aY-A'f,\qquad
 a'=a(a-1)+1-2aY^\top f+f^\top A'f.
$$
Con $C=\det A$, $D=(a-1)C-Y^\top\operatorname{adj}(A)Y$ y las mismas definiciones para los datos nuevos, resulta
$$
 C'=aC-D,\qquad D'=aD,\qquad
 \operatorname{adj}(A')Y'=a\operatorname{adj}(A)Y-C'f.
$$
Por expansión de $(Y')^\top\operatorname{adj}(A')Y'$ se comprueban las tres identidades.

Si existiera una trayectoria infinita con $D_0>0$, $a_0\ge2$, $Y_i$ acotados y parejas independientes de $Y$ en todas las ventanas de cierta longitud, los autovalores de $A_i$ crecerían como $i$ por finitud de las direcciones enteras. Tendríamos $C_i\asymp i^2$, $C_{i+1}/C_i\to1$ y $D_i/C_i\to\infty$ siempre que $a_i\ge2$ finalmente y todos los multiplicadores fueran positivos. En realidad $D_i>0$ fuerza $a_i>1$ en cada paso por la definición de $D_i$. Por tanto $a_{i+1}/a_i^2\to1$, y $C_i/D_i-C_{i+1}/D_{i+1}=1/a_i$ daría una suma racional. Tras borrar un prefijo se tendría crecimiento estricto y no podría haber recurrencia de Sylvester por (3) o por $C_i\to\infty$.

Queda exactamente la dificultad de mantener acotados los representantes $Y'$ en el proceso. A largo plazo cada clase dada por $aY$ módulo $A'\mathbb Z^2$ tiene a lo sumo un representante en una bola fija. Tampoco se sabe deducir de la sola hipótesis de Erdős la existencia de las dos columnas con las cotas del teorema.

[Comprobaciones finitas de las fórmulas](../checks/verificar-243-gram.py). Incluyen estados con factores comunes, agrupaciones de longitudes desiguales e invariantes con $I$ racional.


## 9. Interpretación como momentos de una serie

Para una cola de Erdős, supongamos $C_i\to\infty$ y $\|Z_i\|=O(\sqrt{C_i})$. Podemos empezar en cualquier índice $m$ desde el que se cumpla (1). Pongamos $k_m=0$ y $k_{i+1}=k_i-V_i$. Estos vectores enteros satisfacen
$$
 \sum_{i\ge m}\frac{k_i}{a_i}=\frac{Z_m}{D_m}.
$$
En efecto, para $\mu_i=k_i+Z_i/C_i$ se tiene
$x_i\mu_i-x_{i+1}\mu_{i+1}=k_i/a_i$, pues $x_i=C_i/D_i$. Además
$\|k_{i+1}\|=O(a_i/\sqrt{C_i})$ por la suma de los incrementos de (1). El último término domina la cota ya que $(a_{i+1}/\sqrt{C_{i+1}})/(a_i/\sqrt{C_i})\to\infty$. Esto prueba la convergencia absoluta y $x_i\|\mu_i\|^2\to0$.

Una segunda identidad exacta es
$$
 \frac{k_i k_i^\top}{a_i}+x_{i+1}\mu_{i+1}\mu_{i+1}^\top
      -x_i\mu_i\mu_i^\top
 =\frac{Z_i Z_i^\top}{C_i C_{i+1}}.
$$
Para verificarla se usa $\mu_{i+1}-k_i=a_i Z_i/C_{i+1}$. Así, cuando converge la suma matricial del lado derecho, esta da la matriz de segundos momentos centrados
$$
 \sum_{i\ge m}\frac{(k_i-\mu_m)(k_i-\mu_m)^\top}{a_i}.
$$
La convergencia de las entradas fuera de la diagonal se deduce de la desigualdad de Cauchy y Schwarz.

* En dimensión uno, si $h_i=z_i^2$ y $z_i$ cumple (1), la suma de la derecha vale exactamente $1/C_m$ por telescopado. Esto exige la congruencia de las raíces con su signo, que no se deduce de una congruencia de sus cuadrados en un módulo compuesto.
* En las condiciones del teorema de dos columnas, la suma de la derecha es $A_m^{-1}$ para $m$ suficientemente grande. Basta usar $A_{i+1}=A_i+Y_iY_i^\top$ para obtener $A_i^{-1}-A_{i+1}^{-1}=Z_i Z_i^\top/(C_i C_{i+1})$ y sumar. El término final tiende a cero por la cota de los autovalores del §6.

En ambos casos se obtienen simultáneamente primeros y segundos momentos racionales. La identidad integral de (2), para intervalos finitos, no presupone la convergencia de estos momentos.
