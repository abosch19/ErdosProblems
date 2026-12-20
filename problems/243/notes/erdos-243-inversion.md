# Tres inversiones racionales y tramos constantes

Nota de investigación sobre el [problema 243 de Erdős](https://erdosproblemaday.com/problem/243), sin revisión independiente. Estudiamos el obstáculo que presenta la inversión de las colas. El resultado de esta nota se refiere a raíces **racionales**. Al volver al problema original se obtiene una alternativa precisa que incluye el caso de polinomios sin raíz racional pero con raíz módulo todos los primos.

La [extensión a grados crecientes](erdos-243-grados.md) obtiene otro criterio cuando hay muchas columnas disponibles.

## 1. Enunciado del lema de rigidez

Sean $1\le h_0,\ldots,h_{m+1}\le H$ enteros y $z_0=0$, $z_{k+1}=z_k+h_k$. La inversión en la columna $j$ consiste en hallar los números $Y_{k,j}$ para $0\le k\le j$ que resuelven
$$
 Y_{j,j}=h_j,\qquad
 Y_{k,j}(Y_{k,j}+z_j-z_{k+1})=(z_j-z_k)Y_{k+1,j}
 \quad(0\le k<j). \tag{1}
$$
Diremos que la columna es racional si existe una solución en $\mathbb Q$. Por las ecuaciones mónicas, en tal caso toda la solución elegida es entera. No se requiere asumir ningún signo de las raíces.

**Lema.** Hay constantes absolutas $c,C>0$ con la siguiente propiedad. Si $m\ge C H^{3/4}$ y las columnas $m-1,m,m+1$ son racionales, en la parte central
$$
 \lceil m/4\rceil \le k\le \lfloor m/2\rfloor
$$
hay una sucesión de saltos iguales de longitud al menos
$$
 c\min\{m,m^2/H^{3/2}\}.
$$
En particular, para cada entero $K\ge1$ fijo basta $m\ge C_K H^{3/4}$ para forzar $K$ saltos iguales. Si $m>C H^{3/2}$, aumentando $C$ si es preciso, **todos** los saltos de la parte central son iguales.

El resultado de tres columnas permite decidir cuándo es imprescindible ir más allá de la búsqueda de raíces racionales de las inversas. La clave es estimar la suma de las variaciones de las **diferencias entre dos columnas** y aprovechar la integridad de esas diferencias.

## 2. Signo y cotas de una columna

Fijamos $j$ y ponemos $x_i=Y_{j-i,j}$, $S_i=z_j-z_{j-i}$, de modo que
$$
 x_0=h_j,\quad S_0=0,\quad
 x_i(x_i+S_{i-1})=S_i x_{i-1}. \tag{2}
$$
Ningún $x_i$ es cero. Mientras sean positivos, se tiene $1\le x_i\le H$. De hecho la ecuación equivale a
$$
 x_{i-1}=x_i+\frac{x_i(x_i-h_{j-i})}{S_i}
$$
y obliga a que $x_i$ esté entre $x_{i-1}$ y $h_{j-i}$.

Si se toma por primera vez una raíz negativa en $i$, entonces $|x_i|>S_{i-1}$ y $|x_i|\ge\sqrt{S_i}$ por (2) y $x_{i-1}\ge1$. Se sigue $S_i/|x_i|\le2\sqrt H$, separando $S_i\le2H$ y $S_i>2H$. Todos los términos siguientes reales han de ser negativos. Escribiendo $w_l=|x_l|/S_l$ en esa parte, para $l>i$ resulta
$$
 w_{l-1}=w_l\left(1-\frac{S_l}{S_{l-1}}w_l\right),
 \qquad \frac1{w_{l-1}}\ge\frac1{w_l}+1 .
$$
Por tanto quedan menos de $2\sqrt H$ pasos al tomar una raíz negativa. En las tres columnas de interés todas las entradas desde la diagonal hasta las filas centrales, incluida una fila más a cada lado, son positivas tomando $C$ grande.

En una parte positiva, para $i\ge1$ sea $B_i=S_i/x_i$. La ecuación (2) da exactamente
$$
 B_i=\sum_{l=1}^i\frac{x_l}{x_{l-1}},\qquad
 i-\log H\le B_i\le i+O\big(\sqrt H+\log(iH)\big). \tag{3}
$$
La identidad se obtiene al restar $B_{i-1}$ y la cota inferior de $u\ge1+\log u$. Para la superior escribimos $r_l=x_l/x_{l-1}$. Entonces
$$
 r_l-1=\frac{h_{j-l}-x_l}{S_{l-1}+x_l},\qquad
 r_l^2 x_{l-1}+(r_l-1)S_{l-1}=h_{j-l}.
$$
Si $h_{j-l}<S_{l-1}$, se tiene $(r_l-1)_+\le2\log(S_l/S_{l-1})$. En los índices restantes $(r_l-1)_+\le\sqrt{h_{j-l}}\le\sqrt{S_l}$. En esos índices los $S_l$ al menos se duplican de uno al siguiente y el último es a lo sumo $2H$. La suma de sus raíces es $O(\sqrt H)$. Esto prueba (3).

## 3. La diferencia entre dos columnas

Para cualesquiera dos columnas consecutivas $j,j+1$ de las tres elegidas y una fila central $k$ ponemos
$$
 s=z_j-z_k,\quad u=h_j,\quad y=Y_{k,j},\quad y'=Y_{k,j+1},\quad
 b_k=y'-y,\quad L=\sqrt H+\log(2mH).
$$
Tomamos primero $m$ entre $C H^{3/4}$ y $H^3$, de modo que $L\ll\sqrt H$. En las filas centrales, $j-k\asymp m$ y (3) da, uniformemente,
$$
 y\ll s/m,\qquad y'\ll(s+u)/m,\qquad
 |b_k|\ll u/m+sL/m^2. \tag{4}
$$
En efecto los dos denominadores en $y=s/B_{j-k}$ e $y'=(s+u)/B'_{j+1-k}$ son $\gg m$ y difieren en $O(L)$. De (1) se deduce
$$
 M_k=Y_{k+1,j}-Y_{k,j}=\frac{y(y-h_k)}s,\qquad
 b_{k+1}-b_k=\frac{(y'+y-h_k)b_k-u M_k}{s+u}. \tag{5}
$$
Se tiene $|M_k|\ll s/m^2+h_k/m$. Sustituyendo en la segunda expresión de (5) y usando que $s+u\ge s$, se obtiene
$$
 |b_{k+1}-b_k|\ll
 \frac{u}{m^2}+\frac{u h_k}{ms}+\frac{sL}{m^3}+\frac{h_k L}{m^2}.
$$
Al sumar en las filas centrales, $\sum h_k/s\le\sum\log(s/(s-h_k))\ll\log(2mH)$, porque $s-h_k$ es el $s$ de la siguiente fila. También $s\ll mH$ y $\sum h_k\ll mH$. Por ello
$$
 \sum_k |b_{k+1}-b_k|\ll\frac{H(\sqrt H+\log(2mH))}{m}. \tag{6}
$$
Las mismas fórmulas valen si $m>H^3$, conservando el logaritmo en $L$. La cota es entonces $o(1)$ al crecer $m$, uniformemente para $H<m^{1/3}$.

## 4. Una identidad en una matriz de tres por tres

Los términos de la suma (6) son enteros. Salvo en $O(H^{3/2}/m)$ transiciones del centro, las diferencias $b_k$ se conservan para **ambas** parejas de columnas. Aquí y abajo, si $m>H^3$, no hay excepciones para $m$ grande por (6). Consideremos un intervalo de transiciones sin excepciones. En sus filas, incluyendo la última fila de llegada, existen números $U_k,V_j$ tales que
$$
 Y_{k,j}=U_k+V_j
$$
en las tres columnas. Para cada transición $k$ ponemos $M_k=U_{k+1}-U_k$. La primera ecuación de (5) da
$$
 M_k(z_j-z_k)=(U_k+V_j)(U_k+V_j-h_k). \tag{7}
$$
Si dos de los $V_j$ coinciden, las alturas $z_j$ distintas obligan a que todos los $M_k$ sean cero. Como las entradas son positivas, (7) fuerza en tal caso que todos los $h_k$ del intervalo sean iguales.

Supongamos distintos los tres $V_j$. Cada $M_k$ es no nulo, pues de lo contrario todas las entradas de la fila serían $h_k$. Los polinomios de grado dos
$$
 R_k(V)=z_k+(U_k+V)(U_k+V-h_k)/M_k
$$
coinciden en tres puntos, luego son iguales. Si hay dos transiciones consecutivas, sus coeficientes cuadráticos y lineales obligan a $M_{k+1}=M_k=M\ne0$ y $h_{k+1}=h_k+2M$. Pero usando $U_{k+1}=U_k+M$ y $z_{k+1}=z_k+h_k$ se obtiene $R_{k+1}(0)-R_k(0)=-M$, contradicción. Un intervalo con dos o más transiciones sin excepciones es por tanto constante en sus saltos.

El número de transiciones centrales es $\gg m$. Eligiendo $C$ grande, menos de la mitad son excepcionales y al cortar en ellas queda un intervalo de longitud
$$
 \gg m/(1+H^{3/2}/m).
$$
Para $m>C H^{3/2}$, con $C$ suficientemente grande, (6) excluye cualquier excepción. Esto prueba el lema, incluyendo las posibles filas de borde al sumar (6) hasta la última fila central.

## 5. Qué exigiría un contraejemplo con saltos pequeños

Volvemos a $r_n=a_n^2/a_{n+1}$, $U_n=\prod_{i<n}r_i$ y $V_n=U_{n+1}-U_n$. Bajo las dos hipótesis de Erdős tomamos $D_n=q\prod_{i<n}a_i$, $C_n=D_n\sum_{i\ge n}1/a_i$ y $h_n=C_{n+1}-C_n$, con $q$ el denominador de la suma. En cualquier posición $j$, la inversión (1) se resuelve módulo cada primo divisor de $C_j$ por $Y_{k,j}=-D_k$. Esto sale de $D_k(D_k+C_{k+1})=C_k D_{k+1}$.

Supongamos, además, que para $0\le\alpha<4/7$ se tiene
$$
 (V_n)_+\ll(\log(2+U_n))^\alpha .
$$
En ausencia de la recurrencia de Sylvester, los [lemas 1 y 2 y los §§6–7 de la nota sobre variación](erdos-243-variacion.md) dan tramos positivos de longitud $N$ con $1\le h_i\le H$, $N/H^{3/4}\to\infty$ y, salvo la primera repetición de longitud $o(N)$, ninguna repetición de longitud $K$ para cierta constante absoluta $K$. En efecto, con la notación de esa nota se toma $H=c_0T^\alpha$, $B=\lfloor T^\gamma\rfloor$ con $7\alpha/4<\gamma<1$, y $\beta>\alpha$ y $\eta>0$ tales que $\alpha+\beta(1/2+\eta)<\gamma$. Así $N>B/H$. Estas partes de la prueba de dicha nota no requieren su hipótesis de variación.

Después de la primera repetición tomemos ventanas de $m+2$ pasos con $m=\lceil C_K H^{3/4}\rceil$. En cada terna de posiciones finales consecutivas, salvo los bordes, al menos una inversión debe carecer de raíz racional. Se trata de un polinomio explícito. Para la columna con pasos hacia atrás $S_i$ como en (2) se empieza con $P_0(X)=X-h_j$ y se toma
$$
 P_i(X)=S_i^{2^{i-1}} P_{i-1}\big(X(X+S_{i-1})/S_i\big).
$$
Es mónico entero. Una raíz racional de $P_i$ da y requiere una solución racional de (2) hasta el nivel $i$. Así la propiedad de tener raíz modular en los primos de la altura coexiste forzosamente, a menudo, con la ausencia de raíces racionales a una profundidad controlada.

**Precaución.** Esto no demuestra que esas inversiones sean imposibles. Para un polinomio entero, la existencia de una raíz módulo todos los primos no implica, en general, que tenga una raíz racional. Por ejemplo $(X^2-2)(X^2-3)(X^2-6)$ tiene raíz en cada cuerpo primo y ninguna raíz racional. Tampoco se sabe imponer en las alturas todas las pruebas de profundidad creciente con el coste de los módulos del §5. La restricción $\alpha<4/7$ tampoco forma parte del problema general.
