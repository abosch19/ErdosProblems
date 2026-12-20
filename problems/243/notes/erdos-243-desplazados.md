# Cuándo pueden repetirse factores grandes entre los números $a_i-1$

**Nota de trabajo sobre [Erdős 243](https://erdosproblemaday.com/problem/243).** Resultado parcial sin revisión externa. La prueba es elemental. Da una condición necesaria para todo posible contraejemplo en términos de los enteros originales, sin prescribir ninguna velocidad de convergencia.

## 1. Resultado

Sean $a_1<a_2<\cdots$ enteros positivos, con $a_{n+1}/a_n^2\to1$. Se puede suprimir un prefijo para tener $a_1\ge2$. Pongamos
$$
 B_n=\gcd\left(a_n-1,\prod_{i<n}(a_i-1)\right),\qquad
 b_n=\log B_n,\qquad L_n=\log a_n,\qquad E_n=\sqrt{n2^n}.
$$
Se usan logaritmos naturales. Si $\sum_n 1/a_n$ es racional, entonces
$$
 \min\{b_n,\ |b_n-L_{n-1}|\}=o(E_n). \tag{1}
$$
También se cumple esta fórmula si se sustituye el producto de los $a_i-1$ por su mínimo común múltiplo o, sencillamente, por $a_{n-1}-1$.

Bajo la misma hipótesis de racionalidad, la recurrencia de Sylvester se cumple finalmente si y solo si
$$
 \liminf_{n\to\infty}\frac{b_n}{L_n}>0. \tag{2}
$$
Cuando se cumple la recurrencia el cociente tiende a $1/2$. En un contraejemplo habría infinitos pasos con $b_n=o(E_n)$ a lo largo de esos pasos. La forma de (1) es significativa porque $L_n\sim c2^n$ con $c>0$.

Por ejemplo, una subsucesión en la que $b_n/L_n$ tienda a un número estrictamente entre $0$ y $1/2$ basta para concluir irracionalidad. También basta que $b_n/L_n$ tienda a cero en una subsucesión en la que $b_n\ge\epsilon E_n$ para algún $\epsilon>0$.

En el caso de que la recurrencia falle, hay asimismo separación entre los dos productos distintos
$$
 \log\gcd\left(\prod_{i\le n}a_i,\prod_{i\le n}(a_i-1)\right)=o(E_n). \tag{3}
$$
Se mantiene aquí la hipótesis de racionalidad.

## 2. Colas y polinomios

Escribimos $D_i=q\prod_{l<i}a_l$ para un denominador $q$ de la suma, y $C_i=D_i\sum_{l\ge i}1/a_l$. Son los estados enteros asociados al algoritmo de [Koizumi](https://arxiv.org/abs/2504.05933). Ponemos
$$
 G_i=\gcd(C_i,D_i),\quad p_i=C_i/G_i,\quad v_i=D_i/G_i,\quad
 h_i=C_{i+1}-C_i,\quad q_i=C_{i+1}/G_i,\quad t_i=q_i-p_i.
$$
Así, $q$ y $q_i$ tienen significados distintos. Se tiene
$$
 \begin{split}
 C_{i+1}&=a_iC_i-D_i,\qquad D_{i+1}=a_iD_i,\\
 q_i&=a_ip_i-v_i,\quad \gcd(p_i,q_i)=1,\quad
 k_i=G_{i+1}/G_i=\gcd(q_i,a_iv_i),\\
 p_{i+1}&=q_i/k_i,\qquad v_{i+1}=a_iv_i/k_i .
 \end{split} \tag{4}
$$
En particular $k_i$ es entero. La cola a partir de $i$ es $1/a_i+O(1/a_i^2)$, pues los denominadores crecen al menos geométricamente desde cierto índice. La razón de dos $C_i$ consecutivos da
$$
 d_i=C_{i+1}/C_i=q_i/p_i\to1,\qquad
 \log C_i=o(i),\qquad |t_i|=o(p_i).
$$
También $\log a_i=c2^i+o(1)$ para algún $c>0$. Se suman para ello las diferencias de $2^{-i}\log a_i$ usando $\log a_{i+1}-2\log a_i=o(1)$ y se obtiene la positividad de $c$ iterando $a_{i+1}\ge a_i^2/2$ desde un término grande.

Por eliminación de $D_i$,
$$
 a_{i+1}=f_i(a_i),\qquad f_i(X)=X^2/d_i-X+d_{i+1}.
$$
Para $j>i$ escribimos $F_{i,j}=f_{j-1}\circ\cdots\circ f_i$ y $F_{i,i}(X)=X$.

## 3. Criterio exacto para la imagen de 1

Para todos los índices suficientemente grandes $i$ y todo $j>i$,
$$
 F_{i,j}(1)\in\mathbb Z
 \quad\Longleftrightarrow\quad F_{i,j}(1)=1
 \quad\Longleftrightarrow\quad h_i=h_{i+1}=\cdots=h_j. \tag{5}
$$
No se supone que $j-i$ esté acotado.

**Prueba.** Introduzcamos el racional
$$
 z_l=q_l-p_l F_{i,l}(1),\qquad i\le l\le j.
$$
La sustitución en $f_l$ y $q_l=k_lp_{l+1}$ dan
$$
 z_i=t_i,\qquad z_{l+1}=\frac{z_l(q_l-z_l)}{k_lp_l}. \tag{6}
$$
Si $z_l=r/s$ en forma irreducible con $s>0$, entonces el numerador $r(q_ls-r)$ es coprimo con $s$. Por tanto el denominador reducido de $z_{l+1}$ es divisible por $s^2$. En particular, si $F_{i,j}(1)$ es entero, todos los $z_l$ del intervalo son enteros.

Veamos que esto obliga a que $z_l=t_l$ en cada índice. Al partir de $z_l=t_l$, la fórmula da $z_{l+1}=t_l/k_l$. Pero $k_l\mid q_l$ y $\gcd(t_l,q_l)=1$. Por integridad, $k_l=1$ y $z_{l+1}=t_l$ es coprimo con $p_{l+1}=q_l$. Si $l+1<j$, la integridad de $z_{l+2}$ implica
$$
 p_{l+1}\mid q_{l+1}-z_{l+1}.
$$
Si $l+1=j$ se obtiene lo mismo por $F_{i,j}(1)\in\mathbb Z$. De aquí $t_{l+1}\equiv t_l\pmod{p_{l+1}}$. Dado que $p_{l+1}=q_l\sim p_l$ y ambos saltos son $o(p_{l+1})$, son iguales. Esto cierra la inducción, con un umbral inicial independiente de la longitud. Los $G_l$ no cambian en las transiciones examinadas y $h_l=G_lt_l$ es constante. Al final $z_j=t_j$ da $F_{i,j}(1)=1$.

Para el recíproco basta la identidad
$$
 f_l(1)=1+\frac{h_{l+1}-h_l}{C_{l+1}}. \tag{7}
$$
Esto prueba (5). En particular, bajo las hipótesis de (5) no se puede tener $F_{i,j}(1)=0$.

## 4. Control de todos los pares separados

Escribimos
$$
 F_{i,j}(X)=A_{i,j}(X)/T_{i,j},\qquad
 A_{i,j}\in\mathbb Z[X],\quad T_{i,j}\in\mathbb Z_{>0}.
$$
No exigimos que la representación sea primitiva. Para $m,u\in\{0,1\}$,
$$
 \gcd(a_i-m,a_j-u)\mid A_{i,j}(m)-uT_{i,j}. \tag{8}
$$
Se obtiene sustituyendo $a_i$ por $m$ módulo ese máximo común divisor y usando $A_{i,j}(a_i)=T_{i,j}a_j$.

Sea $H_n=1+\max_{l\le n+1}\log(1+C_l)=o(n)$. Empezando por $A=X$, $T=1$, al aplicar el paso $l$ podemos tomar
$$
 A'=C_l A^2-C_{l+1}AT+C_{l+2}T^2,\qquad T'=C_{l+1}T^2.
$$
En cada paso con $l<j\le n$ se tiene
$$
 \log\max(1,|A'(m)|,T')\le 2\log\max(1,|A(m)|,T)+O(H_n).
$$
Por tanto, si $F_{i,j}(m)\ne u$, el logaritmo del divisor de (8) está acotado por
$$
 O\big(\min(2^i,H_n 2^{j-i})\big). \tag{9}
$$
La primera cota es simplemente $\log a_i$. Para cada $j\le n$ la suma de esta expresión en $i<j$ es $O(\sqrt{H_n 2^j})$, por dos sumas geométricas a ambos lados de $2^i=\sqrt{H_n 2^j}$. Por consiguiente, **incluso sumando en los dos índices**,
$$
 \sum_{\substack{i<j\le n\\F_{i,j}(m)\ne u}}
 \log\gcd(a_i-m,a_j-u)
 =O(\sqrt{H_n 2^n})=o(E_n). \tag{10}
$$
Si se omiten ciertas condiciones para un número fijo de índices iniciales $i$, su coste total es a lo sumo $O(n)$ por la cota trivial.

Para (3) usamos (10) con $(m,u)=(1,0)$ y $(0,1)$. La primera igualdad excepcional es imposible para $i$ grande por (5). La segunda equivaldría a $d_j=1$, pues $f_i(0)=d_{i+1}$ y $f_l(d_l)=d_{l+1}$. Si $d_j=1$ en un índice tardío, $C_j\mid D_j$ y por (4) $C_{j+2}$ es un múltiplo positivo de $C_{j+1}$ con cociente menor que $3/2$. La igualdad se propaga. Las colas pasan a ser $1/(a_j-1)$ y se obtiene la recurrencia de Sylvester por sustracción. En el caso pendiente no ocurre esto. Los términos emparejados de igual índice son coprimos. Finalmente, el máximo común divisor de dos productos divide al producto de los máximos comunes divisores por parejas, como se ve primo a primo. Queda probada (3).

## 5. El coste exacto de un tramo constante

Fijemos un umbral $i_0$ válido en (5) y tan grande que $|h_i|<C_i/2$ para $i\ge i_0$. Para $j>i_0$ sea $s$ el menor índice entre $i_0$ y $j$ con $h_s=\cdots=h_j$. En $b_j$ todos los índices $i<s$ tienen un coste total $o(E_j)$ por (5) y (10), aparte de un prefijo de coste acotado. Si $s=j$, esto prueba $b_j=o(E_j)$.

Si $s<j$, para $s\le l<j$ se tiene
$$
 C_{l+1}(a_{l+1}-1)=(a_l-1)(C_l a_l-h_l). \tag{11}
$$
En particular
$$
 \gcd(a_j-1,a_{j-1}-1)\ge (a_{j-1}-1)/C_j. \tag{12}
$$
Esto da $b_j\ge L_{j-1}-o(E_j)$.

Para la cota superior pongamos $W=C_{j-1}a_{j-1}-h_{j-1}$. La identidad (11) muestra que $a_j-1$ divide a $(a_{j-1}-1)W$. Además $a_i-1$ divide a
$$
 (a_{j-1}-1)\prod_{l=i+1}^{j-1} C_l
$$
para $s\le i<j$, iterando (11). Por ello
$$
 \gcd(a_i-1,W)\le |C_{j-1}-h_{j-1}|\prod_{l=i+1}^{j-1}C_l.
$$
En efecto, $W$ se reduce a $C_{j-1}-h_{j-1}\ne0$ módulo $a_{j-1}-1$. El logaritmo de la cota es $O(jH_j)$. En el máximo común divisor con el producto de los $a_i-1$ del tramo se puede extraer una sola vez $a_{j-1}-1$ y acotar el resto por el producto de estas últimas cotas. Resulta
$$
 b_j\le L_{j-1}+O(j^2H_j)+o(E_j)=L_{j-1}+o(E_j).
$$
Con esto hemos obtenido la fórmula más precisa
$$
 b_j=\mathbf1_{h_j=h_{j-1}}L_{j-1}+o(E_j). \tag{13}
$$
Las dos variantes del máximo común divisor quedan entre el de (12) y el del producto. En (12) solo se usa la cota inferior cuando $h_j=h_{j-1}$. Esto demuestra (1).

## 6. Por qué el segundo caso no puede mantenerse sin Sylvester

Si vale (2), entonces (13) fuerza $h_j=h_{j-1}$ desde cierto índice, es decir, $h_j=h$ constante. Si $h=0$ ya hemos concluido. Si $h\ne0$, por la prueba de (5) finalmente $k_i=1$ y $t_i=T$ constante. Entonces $p_{i+1}=p_i+T$ obliga a $T>0$ y $v_{i+1}=a_iv_i$. Cada $a_i$ es coprimo con $v_i$, ya que cualquier primo común dividiría también a $q_i$ y a $k_i$. Los $a_i$ de esa cola son coprimos dos a dos. Existe por tanto un primo $P$ de uno de ellos que no divide a $T$. A partir del paso siguiente $P\mid v_i$ siempre, mientras que la progresión $p_i$ termina visitando un múltiplo de $P$. Esto contradice $\gcd(p_i,v_i)=1$.

En sentido inverso la recurrencia final implica $h_j=0$ por el telescopaje de las colas. La fórmula (13) da entonces el límite $1/2$ anunciado. También queda claro el obstáculo general. Si los saltos cambian infinitas veces, (13) da información precisa sobre los factores comunes, pero no obliga a que sean grandes en esos índices. No se ha deducido (2) solo del crecimiento cuadrático y la racionalidad.
