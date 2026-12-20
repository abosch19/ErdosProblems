# Una condición local para cualquier contraejemplo a Erdős 243

**Nota de trabajo.** Resultado parcial sin revisión independiente. Las hipótesis son las del [problema original](https://erdosproblemaday.com/problem/243). Se prueba una restricción sobre cualquier intervalo de índices, sin imponer de antemano una cota a los saltos ni una velocidad de convergencia.

## 1. Resultado expresado solo con los términos de la serie

Para enteros positivos estrictamente crecientes $a_n$ tales que $r_n=a_n^2/a_{n+1}\to1$, sean
$$
 U_n=\prod_{j<n}r_j=\frac{a_1\prod_{j<n}a_j}{a_n},\qquad
 V_n=U_{n+1}-U_n=U_n(r_n-1),\qquad \ell(x)=\log_2(\log x)
$$
donde usamos $\ell$ únicamente con $x$ grande. El logaritmo interior es natural.

**Teorema.** Si la suma es racional de denominador reducido $q$ y no se cumple finalmente la recurrencia de Sylvester, entonces $U_n\to\infty$ y, para toda sucesión de intervalos $[s,t]$ con $U_t-U_s\to+\infty$,
$$
 \liminf \frac{\max_{s\le i<t} V_i}{\ell(U_t-U_s)}
 \ \ge\ \frac{a_1}{q}. \tag{1}
$$
Hay una versión más fuerte. El miembro derecho se puede multiplicar por el total acumulado de cancelaciones $G_\infty$ definido abajo. Si $G_\infty=+\infty$ el cociente tiende a infinito.

En particular, bajo el supuesto de racionalidad, **basta una sucesión de intervalos de ascenso neto no acotado y con máximo salto positivo $o(\ell(U_t-U_s))$ para obtener una contradicción**. En realidad esto demuestra irracionalidad en ese caso, pues la recurrencia final daría $U_n$ acotado.

Se parte de las colas de [Koizumi](https://arxiv.org/abs/2504.05933) y del método de bloques prohibidos de [Cook, teorema 7.3 y corolario 7.4](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf). La diferencia que se estudia aquí es el máximo **local** en cualquier intervalo que gane mucha altura, aunque haya incrementos arbitrariamente grandes fuera de él.

## 2. Prueba

Si $\sum 1/a_i=b/q$, escribimos
$$
 D_n=q\prod_{i<n}a_i,\qquad
 C_n=D_n\sum_{i\ge n}1/a_i,\qquad G_n=\gcd(C_n,D_n).
$$
Restar la suma parcial muestra que $C_n$ es un entero positivo. Las identidades
$$
 C_{n+1}=a_nC_n-D_n,\qquad D_{n+1}=a_nD_n
$$
implican $G_n\mid G_{n+1}$. Sea $G_\infty=\lim G_n$, admitiendo infinito. El factor de cancelación al pasar de la cola reducida en $n$ a la siguiente es $G_{n+1}/G_n$.

Como finalmente $a_{n+1}\ge a_n^2/2\ge2a_n$, la cola a partir de $n+1$ es $O(a_n^{-2})$. Por ello
$$
 C_n=\frac{q}{a_1}U_n(1+O(1/a_n))=\frac{q}{a_1}U_n+o(1).
$$
La última igualdad usa $U_n=\exp(o(n))$, consecuencia de $r_n\to1$. Se sigue $C_{n+1}/C_n\to1$, $\log C_n=o(n)$ y
$$
 h_n=C_{n+1}-C_n=(q/a_1)V_n+o(1).
$$
Si $C_n$ volviera infinitas veces a un conjunto acotado, en uno de esos índices tardíos tendríamos $h_n=0$. En tal índice $C_n$ divide a $D_n$ y el numerador reducido es 1. Para ver por qué esto se propaga, sean $p_n=C_n/G_n$ y $q_n=C_{n+1}/G_n$. Se tiene $q_n/p_n\to1$, $p_{n+1}\mid q_n$ y $q_n$ es entero. Si $p_n=1$ suficientemente tarde, necesariamente $q_n=1$ y entonces $p_{n+1}=1$. Inductivamente las colas valen $1/(a_n-1)$ y se obtiene $a_{n+1}=a_n^2-a_n+1$. Así en un contraejemplo $C_n\to\infty$, y también $U_n\to\infty$.

Fijamos cualquier índice $r$ y ponemos $g=G_r$. Para $i\ge r$ los estados $c_i=C_i/g$, $d_i=D_i/g$ son enteros y satisfacen las mismas recurrencias. Afirmamos que, para intervalos $[s,t]$ con $s\ge r$ y $L=c_t-c_s\to\infty$,
$$
 H=\max_{s\le i<t}(c_{i+1}-c_i)\quad\text{satisface}\quad
 H\ge (1-o(1))\ell(L). \tag{2}
$$

Podemos suponer $H\le 2\ell(L)$, pues de lo contrario la cota ya se cumple. Sea $b_0$ el último índice en $[s,t-1]$ con salto positivo. Entonces $c_{b_0}\ge c_s+L-H$. Sea $a_0$ el primer índice del intervalo con $c_{a_0}\ge c_s+L/3$. Se tiene $c_{a_0}\le c_s+L/3+H$ y $a_0<b_0$ para $L$ grande. Además $\log c_i=o(i)$ da $a_0/\log L\to\infty$.

Para todo $a_0\le i\le b_0$ se cumple
$$
 \gcd(c_i,d_i)\mid\gcd(c_{b_0},d_{b_0})
 \mid(c_{b_0+1}-c_{b_0}).
$$
El último entero está entre 1 y $H$. Por consiguiente estos $c_i$ evitan los múltiplos de **todo** divisor de $d_{a_0}$ mayor que $H$. Esto vale incluso si las colas han sufrido cancelaciones en el intervalo.

Construimos ahora muchos divisores coprimos. Por el crecimiento cuadrático $\log a_j=c2^j+o(1)$ con $c>0$, al sumar las diferencias de $2^{-j}\log a_j$. Sea $m=\lfloor\ell(L)\rfloor-C$ con $C$ una constante fija suficientemente grande para que $\log d_{m+1}\le\frac12\log L$. Para $L$ grande, $r<m<a_0$. Ponemos
$$
 b_j=\frac{a_j}{\gcd(a_j,\operatorname{mcm}(d_r,a_r,\ldots,a_{j-1}))}
 \quad(r\le j\le m).
$$
Para $j=r$, la lista del mínimo común múltiplo contiene solo $d_r$. Cada factor retirado de $a_j$ en esta fórmula es a lo sumo $H$. En efecto, el producto de todos ellos es
$$
 \frac{d_{m+1}}{\operatorname{mcm}(d_r,a_r,\ldots,a_m)}.
$$
Este cociente divide a $\gcd(c_{m+1},d_{m+1})$, pues el mínimo común múltiplo elimina los denominadores en $c_r/d_r-\sum_{j=r}^m1/a_j$. Dicho máximo común divisor divide a su vez al de $b_0$, que es a lo sumo $H$.

Para evitar que las potencias de un mismo primo aparezcan en dos módulos, usamos únicamente índices con $b_j=a_j$. Se pierden a lo sumo $\log_2 H$ índices, porque cada factor retirado no trivial vale al menos 2. Los $a_j$ restantes son coprimos dos a dos. Descartamos también los $a_j\le H$, que son a lo sumo $O(1+\log\log(3+H))$ por crecimiento cuadrático. Quedan
$$
 k\ge m-r+1-\log_2 H-O(1+\log\log(3+H))
   =(1-o(1))\ell(L)
$$
divisores coprimos de $d_{a_0}$, mayores que $H$, de producto $\le d_{m+1}\le\sqrt L$.

Por el teorema chino del resto hay bloques de $k$ enteros consecutivos, cada uno múltiplo de uno de los divisores distintos, con período a lo sumo $\sqrt L$. Como $c_{b_0}-c_{a_0}\ge 2L/3-2H$, cabe un bloque entero estrictamente entre esas dos alturas. Ninguna altura del segmento puede pisarlo. La primera vez que se supera su extremo superior se necesita una subida de al menos $k+1$, incluso si hubo descensos previos. Esto demuestra (2).

Si $s<r$, se puede reemplazar $s$ por $r$ perdiendo a lo sumo una constante en el ascenso neto. Para $g$ fijo tenemos $L=(q/(a_1g))(U_t-U_s)+O(1)$ tras ese posible recorte, y $\ell(L)=\ell(U_t-U_s)+o(1)$. Además el error aditivo entre $h_i$ y $(q/a_1)V_i$ está uniformemente acotado. Por (2) el límite inferior de (1) es al menos $a_1g/q$. Como $r$ era arbitrario, se obtiene el factor $G_\infty$.

## 3. Cuánto contribuyen los saltos grandes

La cota local también da una afirmación sobre la suma de los excesos. Sean $0<\kappa<1$ y $0<\tau<\kappa a_1G_\infty/q$. Para cualquier intervalo con $L=U_t-U_s$ suficientemente grande se tiene
$$
 \sum_{i=s}^{t-1}(V_i-\tau\ell(L))_+
 \ \ge\ \frac{L}{4\exp((\log L)^\kappa)}. \tag{3}
$$
En particular, si $\tau<a_1G_\infty/q$, la suma de los excesos acaba superando $L^{1-\epsilon}$ para cualquier $\epsilon>0$ fijo.

Para probarlo ponemos $B=\exp((\log L)^\kappa)$. Desde $s$ avanzamos hasta el primer índice con ganancia neta al menos $B$. Desde ese índice repetimos la operación, siempre sin rebasar $t$. Las porciones completas tienen conjuntos de saltos disjuntos y la última parte incompleta gana menos de $B$. Por (1) cada porción completa contiene un salto mayor que $\tau\ell(L)+1$ para $L$ suficientemente grande, ya que $\ell(B)=\kappa\ell(L)$ y la desigualdad entre las constantes es estricta. Esta aplicación es uniforme, pues un fallo para valores arbitrariamente grandes de $L$ daría una sucesión de intervalos que incumple (1).

Si $S$ es la suma del miembro izquierdo de (3), hay a lo sumo $S$ porciones completas. Cada una aporta menos de $B$ antes de su último salto. Ese salto es a lo sumo $\tau\ell(L)$ más su contribución a $S$. Así
$$
 L\le S(B+\tau\ell(L))+S+B,
$$
lo cual implica (3) porque $\ell(L)=o(B)$ y $B=o(L)$.

## 4. Una condición sobre el mayor exceso futuro

Fijemos $0<\eta<1$. Si falla la recurrencia final bajo racionalidad, definamos $m(n)$ como el primer índice posterior a $n$ con $U_{m(n)}\ge U_n+U_n^\eta$. Existe porque $U_n\to\infty$. Hasta ese primer cruce $U_i<U_n+U_n^\eta$. Como $V_i=U_i(r_i-1)$, la desigualdad (1) implica
$$
 \boxed{\quad\liminf_{n\to\infty}
 \frac{U_n\,\sup_{n\le i<m(n)}(r_i-1)_+}{\log_2\log U_n}
 \ \ge\ \frac{a_1 G_\infty}{q}.\quad} \tag{4}
$$
En efecto, $\ell(U_n^\eta)=\ell(U_n)+\log_2\eta$. La desigualdad sigue siendo cierta al sustituir el supremo finito por el de todos los $i\ge n$.

En particular, si $r_n\le 1+A/n$ finalmente para un $A>0$, entonces cualquier contraejemplo satisface
$$
 \liminf_{n\to\infty}\frac{U_n}{n\log_2\log n}
 \ge \frac{a_1 G_\infty}{Aq}.
$$
Primero (4) da $U_n\gg n$ para $n$ grande, lo que permite sustituir el denominador doble logarítmico por el de $n$ en la cota inferior.

## 5. Ejemplo de subidas aisladas de tamaño arbitrario

Tomemos $a_1=8$, $w_n=\sqrt n$ si $n$ es una potencia de 2 y $w_n=1$ en el resto. Definimos
$$
 a_{n+1}=\left\lceil\frac{a_n^2}{1+w_n/U_n}\right\rceil .
$$
En esta construcción $U_n\sim n$ y $V_n=w_n+o(1)$. Para comprobarlo, si $U_n\ge n/2$, el denominador $1+w_n/U_n$ es a lo sumo 3 y $a_{n+1}\ge a_n^2/3\ge 2a_n$. El redondeo produce
$$
 0\le w_n-V_n\le 9 U_n/a_n^2.
$$
Siempre $U_n\le1+\sum_{j<n}w_j\le 1+n^{3/2}$. Con $a_n\ge8\cdot2^{n-1}$, la cota de error es menor que $1/2$ desde $n=1$ y sumable. Esto cierra la inducción $U_{n+1}\ge(n+1)/2$ y da $U_n=n+O(\sqrt n)$ al sumar la progresión geométrica de las contribuciones de las potencias de 2. En particular $r_n\to1$.

Entre $2^j+1$ y $2^{j+1}$ el aumento neto de $U$ tiende a infinito y todos los $V_i$ del intervalo son a lo sumo 1. La serie de recíprocos es irracional por (1), aunque $\limsup V_i=\infty$.

## 6. Qué falta

El argumento necesita encontrar intervalos con mucho ascenso neto y saltos pequeños. La convergencia de $r_n$ por sí sola permite incrementos de tamaño creciente en todos los pasos. La desigualdad (1) no descarta ese caso.
