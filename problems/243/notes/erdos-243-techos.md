# Pesos con techo e independencia algebraica

[Índice](README.md) · [Parte verificada en Lean](../ceiling.es.md) · [Lemas de transferencia](erdos-243-subseries.md)

**Nota de trabajo.** La parte de independencia algebraica es un argumento en papel sin revisión independiente. El enunciado verificado en Lean es la independencia lineal para todo exponente racional positivo.

## 1. Resultado

Usamos las [hipótesis del problema 243](../README.es.md) y los índices desde cero. Fijamos un **entero** $k\ge1$. Sean
$$
 B_n=\left\lceil\frac{a_n+1}{W_n^k}\right\rceil,\qquad
 W_n=\frac{\prod_{i<n}a_i}{a_n},\qquad x_n=\sum_{i\ge n}\frac1{a_i}.
$$
Para $c_n\in\mathbb Q^s$ pertenecientes a un conjunto finito, definimos
$$
 \alpha=\sum_{n\ge0} c_n B_n x_{n+1}.
$$
El grado de trascendencia de las coordenadas de $\alpha$ sobre $\mathbb Q$ es la dimensión del espacio vectorial generado por los valores de $c_n$ que aparecen infinitas veces.

En particular, en cualquier partición en conjuntos infinitos, las sumas sobre **todas** las partes son algebraicamente independientes. Para una familia infinita basta tomar cualquier subfamilia finita, usando el vector cero fuera de ella y los correspondientes vectores unitarios dentro.

## 2. Reducción a pesos de altura pequeña

Escribimos $x_0=p/q$ en forma irreducible, $D_n=q\prod_{i<n}a_i$, $C_n=D_n x_n$, $d_n=C_{n+1}/C_n$ y $H_n=\log a_n\sim c2^n$ con $c>0$. Se cumplen $a_n x_{n+1}=d_n x_n$, $d_n\to1$ y $\log C_n=o(n)$. Sean
$$
 F_n=(q/C_n)^k,\qquad E_n=B_n-a_nF_n.
$$
Estos números son racionales. Por [la estimación del techo](../ceiling.es.md), para todo índice suficientemente grande
$$
 (1+k/2)F_n\le E_n\le(2+k)q^k+1.
$$
Así, $F_n$ y $E_n$ tienen altura logarítmica $o(n)$, pues sus denominadores dividen a $C_n^k$. Por suma absoluta
$$
 \alpha = \sum_{n\ge0}u_n x_n,\qquad
 u_n=d_n F_n c_n+E_{n-1} c_{n-1},
$$
con segundo sumando nulo para $n=0$. Los $u_n$ tienen altura $o(H_n)$. El conjunto de rectas racionales que contienen estos vectores podría ser infinito. Por ello hay que justificar cómo se recupera una dirección racional fija.

Por un cambio de base racional y la eliminación de un prefijo racional podemos suponer que los $c_n$ frecuentes generan $\mathbb Q^s$. Supongamos que $P(\alpha)=0$ para un polinomio no nulo de grado mínimo. Como en el [§5 de la nota sobre subseries](erdos-243-subseries.md), se toma el cociente por las direcciones racionales en las que $P$ es constante como polinomio, proyectando también los $c_n$. El polinomio resultante sigue teniendo grado mínimo y los símbolos frecuentes siguen generando el espacio proyectado de dimensión positiva. En estas coordenadas
$$
 D_vP(\alpha)\ne0\qquad(v\in\mathbb Q^s,\ v\ne0). \tag{1}
$$
La razón es que $D_vP$ es no nulo y tiene grado estrictamente menor.

## 3. Recuperar una dirección racional

Si los huecos entre símbolos $c_n$ no nulos son acotados, partimos de posiciones no nulas arbitrariamente grandes. Si los huecos son no acotados, elegimos posiciones no nulas precedidas por un número de ceros que tiende a infinito. Pasamos a la diagonal del [§4 de la nota sobre subseries](erdos-243-subseries.md), de modo que cada símbolo a distancia fija $j\ge0$ se estabiliza. Incluimos en el cuerpo $K$ de clases de altura $o(H_n)$ todos los datos racionales pequeños de los desplazamientos fijos.

Supongamos primero que aparecen infinitos símbolos no nulos en la sucesión límite. Usamos superíndices $(j)$ para las clases en $K$. Sea $V$ el espacio sobre $K$ generado por los $u^{(j)}$ de una cola suficientemente avanzada. Los espacios generados por colas se estabilizan, por dimensión finita.

Sea $\ell$ una forma lineal sobre $K$ que anule $V$. Aplicada a $u^{(j+1)}$ da para todo $j$ suficientemente grande
$$
 g_{j+1}= -\frac{E^{(j)}}{F^{(j)}}g_j,\qquad
 g_j=C^{(j+1)}F^{(j)}\ell(c^{(j)}).
$$
Si algún $g_j$ de esa cola fuera no nulo, todos los posteriores lo serían. Elegimos dos posiciones fijas $i<l$ posteriores con el mismo símbolo, posibles por finitud. Al cancelar el valor no nulo de $\ell$ en ese símbolo se obtiene en los representantes de la diagonal
$$
 \left|\frac{C_{n+l+1}F_{n+l}}{C_{n+i+1}F_{n+i}}\right|
   =\prod_{j=i}^{l-1}\frac{E_{n+j}}{F_{n+j}}
   \ge (1+k/2)^{l-i}.
$$
El lado izquierdo tiende a uno porque $C_{n+1}/C_n\to1$ y los desplazamientos están fijos. Es imposible. Por tanto $\ell$ anula los símbolos de la cola. En particular $V$ contiene un vector racional fijo no nulo $v$, tomando un símbolo no nulo que reaparezca infinitas veces.

Elegimos una base de $V$ formada por columnas de una matriz $A$ sobre $K$ y una inversa por la izquierda sobre $K$. Tras desplazar el índice inicial una distancia fija, las coordenadas de todos los $u^{(j)}$ en esa base generan el espacio entero de coordenadas en cada cola. El cambio de escala preserva $o(H_n)$. Para precisión, si $A_n$ son los representantes y $L_n$ la inversa por la izquierda, aplicamos los lemas 1 y 2 de la nota citada a los vectores $L_n u_{n+j}$ y al polinomio $P(Y+AW)$. La matriz $L_n$ se mantiene fija al recorrer los desplazamientos $j$ del desarrollo con inicio $n$. El lema 1 usa solo las identidades formales entre los desarrollos sucesivos, que se conservan al multiplicar todos los términos por la misma matriz. Las estimaciones de truncamiento se conservan por la altura $o(H_n)$ de esa matriz. En cada número fijo de términos iniciales, $A_n L_n u_{n+j}=u_{n+j}$ finalmente.

Si $P_n^*=\sum_{i<n}u_i x_i$, la transferencia da
$$
 P(P_n^*+A_nW)\equiv0
$$
como polinomio en $W$ finalmente en la diagonal. Puesto que $v$ pertenece a la imagen de $A_n$ para esos índices, $D_vP(P_n^*)=0$. Pasando al límite se contradice (1).

## 4. Grupos aislados

Si la sucesión límite tiene último símbolo no nulo en $J$, los intervalos vacíos anterior y posterior tienen longitudes que tienden a infinito. El grupo de vectores $u$ queda entre los desplazamientos $0$ y $J+1$. El prefijo $P_n^*$ tiene altura $o(H_n)$, porque la parte anterior no nula se aleja de $n$. El primer vector $u_n=d_n F_n c_n$ es un múltiplo no nulo de un símbolo racional fijo $v$.

Ponemos $f_i(T)=T+T^2/d_i$ y $f_{n,0}(T)=T$, $f_{n,j+1}=f_{n+j}\circ f_{n,j}$. La función
$$
 R_n(T)=P\left(P_n^*+\sum_{j=0}^{J+1}\frac{u_{n+j}}{f_{n,j}(T)}\right)
$$
tiene grados acotados y coeficientes de altura $o(H_n)$ en el numerador y denominador obtenidos al poner denominador común. En $T=1/x_n$ su valor es $O_A(e^{-A H_n})$ para cualquier $A$ fijo, por el intervalo vacío posterior. Ese valor racional tiene altura $O(H_n)$, luego debe ser cero. Como $1/x_n$ tiene altura $(1+o(1))H_n$, el teorema de la raíz racional fuerza la anulación idéntica del numerador. El coeficiente de $1/T$ es $D_{u_n}P(P_n^*)$. Se obtiene de nuevo $D_vP(\alpha)=0$, imposible por (1).

Esto termina la demostración. El mismo argumento funciona para $\gamma>0$ racional si los $F_n=(q/C_n)^\gamma$ son racionales a partir de cierto índice. En ese caso sus denominadores siguen teniendo altura $o(n)$ por la identidad de potencias.

## 5. Por qué importa la estructura de los pesos

El mero hecho de que $h(u_n)=o(H_n)$ y los vectores generen $\mathbb Q^s$ en cada cola no garantiza independencia algebraica. Para verlo, sean $n_1<n_2<\cdots$ con $n_{j+1}-n_j\to\infty$. Sumamos $x_{n_j}$ alternativamente a dos números $\tau,\rho$, empezando ambos en cero. Al incrementar $\tau$ usamos el vector $(1,0,\rho_{\rm previo})$ y al incrementar $\rho$ el vector $(0,1,\tau_{\rm previo})$. Fuera de esos índices usamos cero.

La suma vectorial es $(\tau,\rho,\tau\rho)$. Sus pesos tienen altura $o(H_n)$ por los huecos crecientes y los denominadores anidados. Generan las tres direcciones en toda cola, puesto que la diferencia entre dos vectores del primer tipo aporta la tercera dirección. Sin embargo, la tercera coordenada es el producto de las dos primeras. La recuperación de una dirección racional fija en el §3 evita precisamente esta dificultad.
