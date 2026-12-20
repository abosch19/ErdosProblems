# Rango de las sumas racionales de colas

[Problema 243](README.es.md) · [English](rank.md) · [Lean](lean/Erdos243/RankWeights.lean)

Sea $a_n$ una sucesión que satisface las [hipótesis de Erdős](README.es.md). Escribimos
$$
 x_n=\sum_{i\ge n}\frac1{a_i},\quad x_0=\frac pq,\quad
 W_n=\frac{\prod_{i<n}a_i}{a_n},\quad
 D_n=q\prod_{i<n}a_i,\quad C_n=D_n x_n.
$$
Usamos fracciones irreducibles con denominador positivo e índices desde cero. Se tiene $C_n\in\mathbb Z_{>0}$ y $C_n\sim qW_n$.

Para $r\ge1$ columnas de pesos enteros $b_{nj}$, sean
$$
 \beta_{nj}=\frac{b_{nj}}{a_n},\qquad S_j=\sum_{n\ge0}b_{nj}x_{n+1}.
$$
Supondremos que las columnas son **independientes en cada cola**. Esto significa que para todo $m$ hay $r$ filas de índices $\ge m$ con determinante no nulo. Equivalentemente, ninguna combinación lineal racional no trivial de las columnas es finalmente cero.

## Una cota necesaria

Si las $\beta_{nj}$ están acotadas, las series convergen absolutamente. Supongamos que todas las sumas son racionales, $S_j=u_j/v_j$. Fijado $L>1$, para todo $m$ suficientemente grande y cualesquiera cotas $|\beta_{nj}|\le t_j$ válidas para todo $n\ge m$, se cumple
$$
 \boxed{1\le L^{r+1}q\,r!\,W_m\prod_{j=1}^r v_j t_j.} \tag{1}
$$
La [prueba formal](lean/Erdos243/RankWeights.lean) permite escoger las cotas $t_j$ de nuevo para cada $m$.

### De las sumas a los residuos enteros

Para $n$ grande, $a_n^2 x_{n+1}\le L$, por el límite de Erdős y $a_{n+1}x_{n+1}\to1$. Por tanto $|b_{nj}x_{n+1}|\le Lt_j/a_n$ para $n\ge m$, lo que prueba la convergencia. Definimos las filas $Z_n$ por
$$
 Z_{nj}=v_j D_n \sum_{i\ge n} b_{ij}x_{i+1},\qquad
 Z_{n+1,j}=a_nZ_{nj}-v_j b_{nj}C_{n+1}.
$$
Como $Z_{0j}=q u_j$, todas sus entradas son enteras. Para $n\ge m$ tenemos $|Z_{nj}|\le Lv_j t_j C_n$.

Las filas $Z_n$ generan $\mathbb Q^r$ en cada cola. En efecto, sus combinaciones $a_n Z_n-Z_{n+1}$ son las filas de los pesos multiplicadas por $C_{n+1}$ y con cada columna escalada por el correspondiente $v_j$. Esos factores son no nulos.

### El primer menor no nulo

Elegimos índices $n_1,\ldots,n_r\ge m$ que minimicen $\sum_i n_i$ entre los que dan $\Delta=\det(Z_{n_i})\ne0$. Si $n_i>m$, restamos a la fila $i$ el vector $a_{n_i-1}Z_{n_i-1}$. Podemos hacer todos estos cambios a la vez. Al desarrollar por multilinealidad, cualquier término que use al menos una fila anterior se anula por minimalidad.

El determinante sigue siendo $\Delta$. Las filas modificadas son múltiplos enteros de $C_{n_i}$, y a lo sumo una fila queda intacta, la de índice $m$. Por tanto
$$
 \prod_i C_{n_i}\le C_m|\Delta|.
$$
Por la fórmula de Leibniz,
$$
 |\Delta|\le r!\left(\prod_i C_{n_i}\right)\left(\prod_j Lv_j t_j\right).
$$
Cancelamos y usamos $C_m\le Lq W_m$ para obtener (1). El argumento no requiere ninguna cota sobre las distancias entre las filas elegidas. [Prueba del argumento del determinante en Lean](lean/Erdos243/Rank.lean).

## Un criterio equivalente para cada rango

Fijemos $r\ge1$. La recurrencia de Sylvester a partir de cierto índice equivale a la existencia de $r$ columnas independientes en cada cola, con todas las $S_j$ racionales y funciones no crecientes $f_j$ en $(0,\infty)$ tales que
$$
 |\beta_{nj}|\le f_j(W_n)\quad\text{finalmente},\qquad
 \lim_{x\to\infty}x\prod_j f_j(x)=0.
$$
En particular, bastan cotas $|\beta_{nj}|\le K_j W_n^{-\gamma_j}$ con $\gamma_j\ge0$ y $\sum_j\gamma_j>1$. Con dos columnas sirven, por ejemplo, exponentes $0.7$ y $0.4$.

* Si falla la recurrencia, $C_n\to\infty$ y por tanto $W_n\to\infty$. Hay índices $m$ arbitrariamente grandes en los que $W_m$ es el mínimo de su cola. Aplicamos (1) con $t_j=f_j(W_m)$ y obtenemos una contradicción.
* Si se cumple, $W_n$ está finalmente acotada por algún $B$ y $a_n x_{n+1}=x_n$ para todo $n$ grande. Para $0\le j<r$ tomamos $e_{nj}=\mathbf1_{n\equiv 2j\bmod 2r}$ y $b_{nj}=a_n e_{nj}-e_{n+1,j}$. En los índices pares las filas contienen los múltiplos de los vectores coordenados. Las colas se cancelan al sumar $e_{nj}x_n-e_{n+1,j}x_{n+1}$. Cada prefijo es racional y los productos $e_{nj}x_n$ tienden a cero. Sirve $f_j(x)=\mathbf1_{x\le B}$.

[Construcción y equivalencia en Lean](lean/Erdos243/RankConverse.lean) · [Equivalencia con el enunciado del catálogo](lean/Erdos243.lean).

## Aplicación a sumas explícitas

Esta consecuencia se deduce en papel de (1). Sean $k\ge r\ge1$ y
$$
 d_n=\left\lfloor\frac{a_n}{(n+1)W_n^{1/r}}\right\rfloor,\qquad
 T_j=\sum_{n\equiv j\bmod k}d_n x_{n+1}\quad(0\le j<k).
$$
Entonces
$$
 \dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{1,T_0,\ldots,T_{k-1}\}\ge k-r+2.
$$
En efecto, $W_n$ está separado de cero finalmente, pues $C_n\sim qW_n$ es entero positivo. Además $\log W_n=o(n)$ por $W_{n+1}/W_n\to1$, mientras que $a_n$ crece al menos geométricamente. De ahí que $d_n>0$ finalmente y que las series converjan absolutamente.

Si hubiera $r$ combinaciones linealmente independientes de los $T_j$ con valor racional, podríamos tomar coeficientes enteros. Sus pesos serían independientes en cada cola, pues cada clase de residuos aparece infinitas veces con $d_n>0$. Hay índices $m$ arbitrariamente grandes tales que $W_n\ge W_m/2$ para todo $n\ge m$, tomando valores cercanos al ínfimo positivo de cada cola. Para alguna constante $K$ fijada por los coeficientes, podemos tomar todos los $t_j$ iguales a $K/((m+1)W_m^{1/r})$. El lado derecho de (1) tiende a cero. Así, la aplicación de $\mathbb Q^k$ a $\mathbb R/\mathbb Q$ dada por los $T_j$ tiene núcleo de dimensión a lo sumo $r-1$, lo que demuestra la cota.

Un [resultado complementario](ceiling.es.md) demuestra independencia lineal completa para otros pesos, que usan un desplazamiento y el redondeo hacia arriba.

La [nota sobre determinantes de Gram](notes/erdos-243-gram.md) estudia el caso límite de dos residuos de tamaño $O(\sqrt{C_n})$ con pares independientes a distancias acotadas. La [extensión a tramos proporcionales](notes/erdos-243-tramos.md) trata también distancias crecientes. Dos de sus argumentos aritméticos están verificados en [Lean](lean/Erdos243/Intervals.lean).

**Alcance.** La cota de rango y la equivalencia están formalizadas. La aplicación final es una deducción adicional. Sigue pendiente obtener, a partir de las solas hipótesis de Erdős, una familia con las propiedades del criterio o cualquier otra prueba de la recurrencia.
