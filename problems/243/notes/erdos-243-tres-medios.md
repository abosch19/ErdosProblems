# Incrementos positivos y el exponente 3/2 en el problema 243

**Nota de trabajo. Resultado parcial, pendiente de revisión independiente.** El objetivo es permitir cambios de los saltos en cada paso, sin exigir que se mantengan en una misma banda durante intervalos largos. Combinamos la criba sobre alturas de [DotCSV](https://erdosproblemaday.com/submission/vn8hxe) y de la nota local [Dos criterios de irracionalidad](erdos-243.md) con una restricción de aproximación en curvas, y contamos los valores de un salto teniendo en cuenta la longitud de su repetición. Usamos logaritmos naturales.

## 1. Resultado

Para enteros positivos estrictamente crecientes $a_i$, sea
$$
 r_i=a_i^2/a_{i+1}\to1,\qquad U_i=\prod_{j<i}r_j,
 \qquad V_i=U_{i+1}-U_i.
$$

**Teorema.** Si para alguna constante $0\le\alpha<3/2$ se cumple
$$
 0<V_i\ll (\log(2+U_i))^\alpha\quad(i\text{ grande}),
 \qquad |V_{i+1}^{1/3}-V_i^{1/3}|\to0, \tag{1}
$$
entonces la racionalidad de $\sum_i 1/a_i$ obliga a la recurrencia final de Sylvester. Por tanto, si además $U_i$ no está acotada, la suma es irracional. Basta asimismo que $V_i$ no tienda a cero en (1).

En particular, en un contraejemplo con saltos finalmente positivos y cambios de sus raíces cúbicas tendiendo a cero se tendría
$$
 \limsup_i\frac{\log(2+V_i)}{\log\log(2+U_i)}\ \ge\ \frac32 .
$$
Se puede cambiar $V_i$ por su parte positiva en la cota superior y en la condición de variación, omitiendo la exigencia de positividad. Al final se da otra versión para cambios de signo. La conjetura completa del [problema 243](https://erdosproblemaday.com/problem/243) no incluye (1).

## 2. Numeradores y escalas

Bajo racionalidad con denominador $q$ usamos las colas enteras de [Koizumi](https://arxiv.org/abs/2504.05933)
$$
 D_i=q\prod_{j<i}a_j,\qquad C_i=D_i\sum_{j\ge i}1/a_j,\qquad h_i=C_{i+1}-C_i .
$$
Restar la suma parcial da la integridad y
$$
 C_{i+1}=a_iC_i-D_i,\qquad D_{i+1}=a_iD_i,\qquad
 D_i(D_i+C_{i+1})=C_iD_{i+1}. \tag{2}
$$
Como $U_i=\exp(o(i))$ y $a_{i+1}\ge a_i^2/2\ge2a_i$ finalmente, la cola es $1/a_i+O(1/a_i^2)$ y se tiene
$$
 C_i=(q/a_1)U_i+o(1),\qquad h_i=(q/a_1)V_i+o(1),\qquad C_{i+1}/C_i\to1. \tag{3}
$$
Un salto nulo tardío da $C_i\mid D_i$. El numerador siguiente se mantiene y el de dos pasos después es un múltiplo suyo con cociente menor que $3/2$. La igualdad se propaga. Las colas se convierten en $1/(a_i-1)$ y se obtiene por sustracción la recurrencia. Supondremos por contradicción que no hay recurrencia final. De ahí que $h_i\ne0$ finalmente y $C_i\to\infty$ por integridad.

Por (1) y (3), a partir de cierto índice los $h_i$ son enteros positivos con
$$
 h_i\ll (\log(2+C_i))^\alpha,\qquad
 |h_{i+1}^{1/3}-h_i^{1/3}|=o(1). \tag{4}
$$
En la variante sobre partes positivas, la distancia entre 0 y la raíz cúbica de un entero positivo excluye cambios de signo tardíos y $C_i\to\infty$ obliga a elegir el signo positivo.

Usaremos la selección de primos siguiente, reforzando el control del mayor primo mediante cotas para **todos** los productos iniciales. Para un $\rho>2$ fijo y tan próximo a 2 como queramos, existen productos libres de cuadrados $P\to\infty$ con factores $p_1<\cdots<p_d$, tales que
$$
 P\mid D_i\ (i>P^2),\qquad
 \prod_{l=1}^{d-k} p_l\ge P^{\rho^{-k}}\quad (1\le k<d),\qquad d\to\infty. \tag{5}
$$
En efecto, $D_{m+1}/\operatorname{mcm}(q,a_1,\ldots,a_m)$ divide a $C_{m+1}$ por sustracción del prefijo. Cada término mayor que 1 que no aporte un primo nuevo multiplica el cociente al menos por 2. Como $\log C_{m+1}=o(m)$, podemos elegir un primo nuevo por término salvo $o(m)$ excepciones. Descartamos los menores o iguales a $\sqrt m$ y ordenamos los restantes. Sus sumas iniciales de logaritmos $S_i$ hasta el índice $l=m-o(m)$ cumplen $S_l=O(2^m)$ porque $a_{i+1}\le2a_i^2$ finalmente. Tomemos $d$ en que $S_i/\rho^i$ sea mínimo, $1\le i\le l$. Este mínimo tiende a cero por la cota en $l$, así que $d\to\infty$. El producto hasta $d$ es mayor que $\sqrt m$ y satisface (5).

Sea $\alpha<\lambda<3/2$, $\lambda>0$. Escribimos
$$
 T=P^{1/\lambda},\qquad X=e^T .
$$
En la travesía de $[X,2X]$ por las alturas $C_i$ todos los saltos son $\le P$ y de hecho $o(P)$. Todos los índices de esa travesía son mayores que $P^2$, pues (4) da $h_i\ll\sqrt{C_i}$, luego $C_i=O(i^2)$. En ella hay $\gg X/P$ alturas diferentes.

Sea un tramo de saltos constantes $v<P$. Tomemos el primer primo $p$ de (5) que no divide a $v$ y $M=\prod_{p_l<p}p_l$. Entonces
$$
 M\mid v,\qquad \text{longitud del tramo}<p. \tag{6}
$$
En efecto, en $p$ posiciones consecutivas alguna altura sería cero módulo $p$, lo que en (2) obliga a que también lo sea la siguiente, imposible por $p\nmid v$. Esta prueba funciona también para un tramo truncado dentro de la travesía. El mismo argumento con un $P$ fijo grande excluye un valor positivo constante para siempre. Por la discreción de las raíces cúbicas en cada conjunto acotado y la segunda condición de (4), concluimos que $h_i\to\infty$. Al cambiar de $u$ a $v$ se tiene
$$
 v\sim u,\qquad |u-v|=o(u^{2/3}). \tag{7}
$$
También cualquier número fijo de saltos previos es asintótico a $u$.

## 3. Regla de criba

Fijaremos un patrón de un número acotado de tramos constantes, especificando valor y longitud. Su longitud total y su ascenso son $T^{O(1)}$. Las alturas en posiciones escogidas son $C+s_j$ con $C$ la altura inicial y $s_j$ distintos por positividad. Si en cada una se prohíbe la divisibilidad por primos de una unión de clases de Frobenius de proporción $\delta_j$, el número de $C\le 2X$ posibles es a lo sumo
$$
 X T^{-\sum_j\delta_j+o(1)} . \tag{8}
$$
Se exige un número fijo de pruebas, en cuerpos de descomposición de polinomios mónicos enteros de grado acotado y coeficientes $T^{O(1)}$. Se pueden omitir primos divisores de un entero positivo $T^{O(1)}$. Los factores implícitos y los grados se fijan antes de hacer crecer $T$.

Esta es la estimación del [§3 de la primera nota](erdos-243.md). Recordamos los detalles para fijar la uniformidad. Los cuerpos tienen grado acotado y discriminante $T^{O(1)}$, usando como generador una combinación lineal entera de las raíces con coeficientes acotados que separe los encajes. Para cualquier $\xi>0$ fijo y $y\ge\exp(T^\xi)$, el [corolario 1.2 de Thorner y Zaman](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-s.pdf) da el término principal de Chebotarev uniforme con error relativo $o(1)$. Un posible cero excepcional $\beta$ satisface $1-\beta\gg_\eta |D|^{-\eta}$ para todo $\eta>0$ por la reducción de [Stark](https://gaati.org/zykin/zykin/2005_BS.pdf#page=4) al caso cuadrático y el teorema de Siegel, siendo $D$ el discriminante del cuerpo de Galois. Por ello el término del cero es despreciable en ese rango. Se usa el teorema de los primos para el cuerpo trivial.

Tomamos $r=2\lceil(\log T)^2\rceil$, $z=\exp(T/(8r))$ y solo primos de $[\exp(T^\xi),z]$, con $0<\xi<1$. Son mayores que las diferencias de desplazamientos. Si $g(p)$ cuenta las clases de $C$ prohibidas módulo $p$, por suma parcial $\sum g(p)/p=((1-\xi)\sum_j\delta_j+o(1))\log T$. La inclusión-exclusión truncada al orden par $r$ da la cota superior. El error al redondear las clases chinas es a lo sumo $(1+O(z))^r\le X^{1/4}$. El error al completar el producto principal, dividido por $X$, es a lo sumo $\sum_{l>r}(O(\log T))^l/l!$, menor que cualquier potencia inversa fija de $T$. Aplicamos $\prod(1-g(p)/p)\le\exp(-\sum g(p)/p)$ y hacemos $\xi$ arbitrariamente pequeño. No se requiere independencia entre las extensiones en distintas posiciones.

## 4. Restricción diofántica cerca de 1

Para $x=a/b$ racional reducido con $b>0$, sea $H(x)=\max(|a|,b)$. Si $f\in\mathbb Q[X]$ es fijo, de grado al menos 3, sin raíces múltiples, y $\epsilon>0$, solo hay un número finito de racionales $x$ tales que
$$
 0<|x-1|\le H(x)^{-\epsilon},\qquad f(x)\text{ es un cuadrado racional}. \tag{9}
$$
Para grado al menos 5 basta [Faltings](https://math.mit.edu/~poonen/papers/current_events2020.pdf) en el modelo liso de $y^2=f(x)$. Para grado 3 o 4 usamos el [teorema de aproximación de Siegel, Silverman IX.3.1](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=290). En efecto, pasamos a un cuerpo numérico fijo en que sean racionales un punto de ramificación y las fibras sobre 1. Tomando el punto de ramificación como origen de la curva de género uno, $x$ es una función par porque la involución hiperelíptica es la negación. En una supuesta sucesión infinita, tras extraer una subsucesión los puntos se acercan en una plaza arquimediana a un punto fijo sobre 1. La distancia local es $O(|x-1|^{1/e})$ con $e=1$ o $2$ por el desarrollo en un parámetro local. El logaritmo de esa distancia dividido por la altura logarítmica de $x$ tendría límite superior negativo. Siegel da límite cero, contradicción. El cambio entre alturas absolutas y relativas a un cuerpo fijo solo introduce un factor constante.

Usaremos (9) con $x=u/v$ y también con $r=\sqrt{x}$ si es racional. Por (7), $x\to1$, $x\ne1$, $H(x)\le\max(u,v)$ y $|x-1|=o(u^{-1/3})$. En consecuencia la condición de aproximación en (9) vale, por ejemplo, con $\epsilon=1/4$ para todas las transiciones tardías. Lo mismo se cumple para $r$ pues $H(r)^2=H(x)$. Para una lista finita fija de polinomios, ninguna excepción de (9) persiste.

## 5. Restricciones al comenzar un tramo

Para $p\mid C_j$, $S_0=0$, $S_t=\sum_{i=1}^t h_{j-i}$, $x_t=-D_{j-t}$, (2) da en $\mathbb F_p$
$$
 x_0=h_j,\qquad x_t(x_t+S_{t-1})=S_t x_{t-1}. \tag{10}
$$
La proporción de primos que se puede prohibir en esa posición se llama aquí la ganancia en (8).

### 5.1. Producto no cuadrado

Si $u=h_{j-1}$, $v=h_j$ y $uv$ no es cuadrado, se obtiene **siempre** una ganancia de al menos $5/8$ en la primera posición. Salvo un conjunto de opciones que contaremos en el §7, se obtiene una ganancia $1-\varepsilon_R$, con $\varepsilon_R\to0$ al aumentar una profundidad fija $R$.

En efecto, con $g_t(X)=X(X+S_{t-1})/S_t$ se toman los polinomios mónicos
$$
 F_0(X)=X-v,\qquad F_t(X)=S_t^{2^{t-1}} F_{t-1}(g_t(X)).
$$
Tienen coeficientes enteros de tamaño $P^{O_R(1)}$. Los productos de los discriminantes de los pares de hijos de cada nivel son
$$
 L_t(v)=(-4S_t)^{2^{t-1}}F_{t-1}(-S_{t-1}^2/(4S_t)).
$$
Son formas afines de coeficientes enteros en $v$ y de ceros distintos, a distancia $\asymp_R u$ de los candidatos $v$ de (7). Para comprobarlo se dividen saltos y variables por $u$. El límite de $g_t$ es $G_t(X)=X(X+t-1)/t$ y su valor crítico es $w_t=-(t-1)^2/(4t)$. Los ceros normalizados tienden a $G_1\circ\cdots\circ G_{t-1}(w_t)$. El primero es cero, el segundo $1/64$ y los siguientes son positivos estrictamente decrecientes. Para $t\ge2$, $w_{t+1}$ está entre $-(t-1)/2$ y cero y $G_t$ lleva $[w_{t+1},0]$ de modo creciente a un subintervalo de $(w_t,0]$. El último mapa $G_1$ invierte el orden sobre los negativos.

Cuando las clases cuadráticas de $L_1,\ldots,L_R$ son independientes, el grupo del árbol binario es completo. Recordamos la inducción del [§4 de la primera nota](erdos-243.md). El grupo completo de profundidad $t-1$ tiene exactamente $t-1$ caracteres cuadráticos independientes. En un nivel nuevo, un carácter en los intercambios de hermanos ha de ser invariante bajo permutación transitiva, de modo que solo se añade el signo total. Los productos de diferencias de hermanos realizan esos caracteres como raíces cuadradas de los $L_i$. Por tanto la independencia implica que el nuevo núcleo de intercambios contiene un vector de peso impar. Ese núcleo es un subespacio binario invariante. Si fuera propio, su ortogonal tendría un número impar de vectores no nulos, alguno fijo bajo el grupo de orden potencia de dos del nivel anterior. Por transitividad el fijo tendría todas las entradas iguales a uno, lo que contradice el peso impar. El grupo es, pues, completo.

La probabilidad de que un automorfismo uniforme fije alguna hoja cumple $\varepsilon_0=1$, $\varepsilon_{t+1}=\varepsilon_t-\varepsilon_t^2/2$ y tiende a cero. La ausencia de hojas fijas impide una raíz modular, salvo en los primos de los discriminantes o los $S_t$, que se omiten. Finalmente $L_1=4uv>0$ es no cuadrado y $L_2=u^4-16(u+h_{j-2})^2uv<0$ por (7). De ahí la independencia en profundidad 2 sin excepción, y $1-\varepsilon_2=5/8$.

### 5.2. Producto cuadrado

Si $uv$ es cuadrado y $h_{j-2}$ tiene la misma parte libre de cuadrados que $u$, la ganancia es al menos $1/4$. Escribimos los tres saltos como $d a^2,d b^2,d c^2$ con $b\ne c$. Los discriminantes del segundo paso de (10), tras quitar cuadrados, son
$$
 b^4\pm4bc(a^2+b^2).
$$
El de signo menos es negativo por (7). El de signo más no puede ser cuadrado por el [lema 3 de la nota sobre variación](erdos-243-variacion.md), pues las diferencias de raíces cúbicas tienden a cero. Los dos son independientes por sus signos y el hecho de ser no cuadrados. Prohibimos que ambos sean no residuos a la vez, es decir, descartamos los primos para los cuales ambos símbolos valen $-1$.

Si $uv$ es cuadrado y $h_{j-2}$ tiene una parte libre de cuadrados distinta, provisionalmente no contamos ninguna ganancia en la primera posición. En este caso $u$ apareció una sola vez en el tramo precedente y el producto al entrar en $u$ fue no cuadrado. Se tendrá en cuenta ese hecho al hacer el recuento.

## 6. Ganancia en las repeticiones

Fijemos $L\ge5$ y consideremos un cambio $u\to v$ seguido de suficientes saltos $v$ para examinar las posiciones indicadas. Usamos $x=u/v$ y
$$
 N_i=-i(3i+4),\qquad
 A_t=(t-1)(t+3)+4x,\qquad B_t=-(t-1)(3(t-1)+4x).
$$
Como se muestra por (10) en el [§2 de la nota sobre variación](erdos-243-variacion.md), en la posición del $t$-ésimo salto $v$ para $2\le t\le L$ podemos excluir los primos para los cuales todos los $N_1,\ldots,N_{t-2},B_t,A_t$ son no residuos. En efecto, mientras la inversión sigue en $v$, las dos opciones del paso $i<t$ son $v$ y $-iv$. Al tomar $-iv$ con $i\le t-2$ el siguiente discriminante es $v^2 N_i$. Las dos opciones restantes del último paso tienen discriminantes $v^2 A_t$ y $v^2 B_t$.

Decimos que la prueba de $t$ es favorable si, en $\mathbb Q^*/\mathbb Q^{*2}$,
$$
 [A_t]\notin\langle[N_1],\ldots,[N_{t-2}],[B_t]\rangle. \tag{11}
$$
La conjugación compleja cambia el signo de las raíces de todos los negativos, por lo que la condición de no residuos es compatible en ellos. Por (11) se puede cambiar además el signo de la raíz de $A_t$. En una prueba favorable la ganancia es entonces al menos $2^{-t}$ por la extensión multicuadrática correspondiente.

### 6.1. Cuando $uv$ no es cuadrado

Hay a lo sumo dos pruebas desfavorables entre $2$ y $L$ para índices tardíos. En efecto, cada fallo da
$$
 c_t A_t B_t^{e_t}\in\mathbb Q^{*2},\qquad e_t\in\{0,1\},
$$
donde $c_t$ es un producto de algunos $N_i$. Cada polinomio en $x$ del primer miembro tiene como factor con mayor término constante después de normalizar el coeficiente de $x$ a 4 precisamente $4x+(t-1)(t+3)$. Los demás factores, si los hay, tienen constante menor, y estos máximos son estrictamente crecientes con $t$. Las filas de paridades de los factores lineales de tres fallos distintos serían, por tanto, linealmente independientes sobre $\mathbb F_2$. Hay una combinación de las tres que vale uno en tres columnas simultáneamente. Basta hallar una submatriz invertible de tres columnas. Multiplicando las igualdades correspondientes y quitando cuadrados obtendríamos un polinomio sin raíces múltiples de grado al menos 3 que toma valor cuadrado en $x$. El número de posibilidades para ese polinomio es acotado y fijo porque $L$ es fijo. Esto contradice (9).

En un tramo de longitud al menos $L$ obtenemos así, además de la primera posición,
$$
 \text{ganancia adicional}\ \ge\ \sum_{t=4}^L 2^{-t}=1/8-2^{-L}. \tag{12}
$$
Si las pruebas de 2 y 3 son favorables, contamos en su lugar al menos $3/8$ adicionales.

### 6.2. Cuando $uv$ es cuadrado

Sea $r=\sqrt{x}=a/b$ racional reducido. Cualquier fallo con $e_t=1$ produciría un producto de dos formas $4r^2+c$ con constantes positivas distintas, salvo escalar. Es una cuártica sin raíces múltiples, imposible por (9). Del mismo modo dos fallos con $e_t=0$ son imposibles. Ninguna de las pruebas $t=2,3,4$ puede fallar. En las dos primeras, puesto que $A_t>0$, el fallo con $e_t=0$ requiere que $A_t$ sea cuadrado. En la tercera podría tener además clase $35$ por $N_1=-7$, $N_2=-20$. Pero $4a^2+21b^2=35z^2$ con $z$ entero es imposible. Si $3\nmid a$ se contradice el residuo módulo 3 y si $3\mid a$ la valoración de la izquierda en 3 es impar.

Para excluir la clase trivial en esas tres pruebas usamos (7). Tenemos $a=b+s$ con $0<|s|=o(b^{1/3})$, ya que $v$ es un múltiplo de $b^2$ y $|u/v-1|=o(v^{-1/3})$. Si $A_t$ fuese cuadrado, la raíz de
$$
 (t+1)^2 b^2+8bs+4s^2
$$
sería entera. Es $(t+1)b+4s/(t+1)+O_t(s^2/b)$. Por el denominador fijo tendría que coincidir con los dos primeros términos. Al elevarlos al cuadrado el coeficiente de $s^2$ sería $16/(t+1)^2\ne4$, imposible.

Podemos perder, por tanto, a lo sumo $2^{-5}$ de la suma $\sum_{t=2}^L2^{-t}$. A continuación recuperamos esa cantidad en la posición 3.

**La tercera posición.** La primera bifurcación, dividiendo por $v$, da $1$ o $-1$. Desde $1$ la segunda da $1$ o $-2$, y se descartan ambas posibilidades en la tercera exigiendo que $A_3$ y $B_3$ sean no residuos. Desde $-1$ la segunda da las dos raíces $z,\bar z$ de $Z^2+Z+2=0$, con discriminante $-7$. Los dos discriminantes del último paso en esa rama, salvo cuadrados, son
$$
 D=1+(2+x)z,\qquad \bar D=1+(2+x)\bar z,\qquad
 D\bar D=2x^2+7x+7.
$$

Consideremos el cuerpo $K=\mathbb Q(\sqrt{-7},\sqrt{A_3},\sqrt{B_3})$. La clase de $A_3$ es independiente de las otras dos por (11). Si $[B_3]=[-7]$, entonces $7(3+2r^2)$ sería cuadrado. **En este supuesto no hace falta el recuento en $K$**. Los dos signos negativos de $B_3$ y $-7$ coinciden, y con el de $A_3$ se obtiene ya una ganancia $1/4>5/32$. En lo que sigue consideramos el caso $[B_3]\ne[-7]$, que es el de los tres generadores independientes.

La clase de $D\bar D$ no está en el grupo de clases de los tres generadores. En efecto, $2r^4+7r^2+7$ es separable y no comparte raíces con $3+r^2$ ni con $3+2r^2$. Multiplicarlo por cualquier producto de estos últimos y constantes no nulas daría un polinomio sin raíces múltiples de grado al menos 4. Se aplica (9). Por ello $D\bar D$ no es cuadrado en $K$. Tampoco puede serlo uno solo de $D,\bar D$, por conjugación. Las clases de los dos son independientes en $K$.

La proporción de automorfismos que cambian de signo las tres raíces iniciales de $K$ es $1/8$. Se añade la posibilidad de cambiar los signos de las de $A_3,B_3$ y fijar la de $-7$, también de proporción $1/8$ en $K$. En este caso, entre los levantamientos a $K(\sqrt D,\sqrt{\bar D})$ una cuarta parte cambia el signo de ambas raíces adicionales. El conjunto descrito es estable por conjugación porque las dos ramas se tratan simétricamente. Los primos correspondientes impiden todos los caminos. La ganancia en la tercera posición es al menos $1/8+1/32=5/32$.

Resulta que los tramos de longitud al menos $L$ con $uv$ cuadrado dan
$$
 \text{ganancia adicional}\ \ge\ 1/2-2^{-L}. \tag{13}
$$
Todos los campos usados en los §§5 y 6 tienen los tamaños permitidos en (8). En el último caso se usa, por ejemplo, el polinomio $(X^2-D)(X^2-\bar D)$ de coeficientes racionales, escalando las raíces por un común denominador. Los primos de denominadores, discriminantes no nulos o factores no nulos omitidos se excluyen con un producto $P^{O_{R,L}(1)}$.

## 7. Cuántos tramos hay que contar

Fijados los saltos anteriores, llamaremos excepcional a un candidato $v$ que cumpla cualquiera de las siguientes condiciones.

* El producto $uv$ es cuadrado.
* Las $R$ clases del §5.1 son dependientes.
* Falla (11) en $t=2$ o $t=3$.

Para un $M$ libre de cuadrados de (6) el número de candidatos excepcionales con $M\mid v$ es
$$
 \le P^{o(1)}\left(1+\frac{P^{1/6}}{\sqrt M}\right). \tag{14}
$$

Para ver esto, cada excepción se expresa por un producto cuadrado de un número acotado de formas afines de raíces distintas en $v$, por un escalar, incluyendo al menos una forma no constante. Para la primera condición usamos $uv$. Para la segunda usamos los $L_i$ del §5.1. En la tercera, al sustituir $x=u/v$ y quitar cuadrados, las formas posibles son $v$, $(t-1)(t+3)v+4u$ y $3(t-1)v+4u$. La constante puede incluir los $N_i$. Las formas y constantes, tras eliminar denominadores, tienen coeficientes $P^{O(1)}$ y los ceros están a distancia $\asymp u$ del intervalo considerado.

Extraemos los contenidos y fijamos una de las formas primitivas $av+b$ que aparecen. Escribamos $av+b=m z^2$, $z\ge0$, con $m$ libre de cuadrados con signo. Cada primo de $m$ divide el producto de los contenidos y escalares o alguno de los determinantes entre pares de formas primitivas. Por el número de divisores de un entero no nulo $P^{O(1)}$ tenemos $P^{o(1)}$ opciones para $m$. Por (7), fijado $m$, el intervalo para $z$ tiene longitud
$$
 O\left(u^{1/6}\sqrt{|a|/|m|}\right).
$$
Además
$$
 m z^2\equiv b\pmod{|a|M},\qquad \gcd(a,mz)=1.
$$
Al suprimir $M_0=\gcd(M,m)$ del módulo, quedan $P^{o(1)}$ clases posibles de $z$ módulo $|a| M/M_0$. Para los primos de $a$ se trata de raíces de una unidad incluso si el exponente ha subido en uno. Para los primos restantes el módulo es libre de cuadrados y hay a lo sumo dos raíces por primo. En cada clase el recuento queda acotado por una constante por
$$
 1+\frac{u^{1/6} M_0}{\sqrt{|am|} M}
 \ \le\ 1+\frac{P^{1/6}}{\sqrt M},
$$
porque $M_0^2\le |m|M$. Esto prueba (14). Sin restricción de excepcionalidad hay simplemente $O(1+P^{2/3}/M)$ opciones.

**Contar también la longitud.** Sea $k$ el número de primos de $P$ mayores o iguales al primer primo $p$ que falta en $v$. Escribamos $s=\log M/\log P$ y $\tau=\log p/\log P$. Por (5) y (6)
$$
 \tau\le (1-s)/k,\qquad
 s\ge\rho^{-k}\quad\text{si } k<d .
$$
Hay a lo sumo $d\le\log_2 P$ opciones para este $p$. Por tanto, en potencias de $P$, el coste de describir un tramo largo, incluyendo la longitud, está acotado, salvo $o(1)$ en el exponente, por
$$
 \begin{array}{ll}
 \tau+(2/3-s)_+ \le 11/12+O(\rho-2)&\text{en general},\\
 \tau+(1/6-s/2)_+ \le 1/2+O(\rho-2)&\text{si es excepcional}.
 \end{array} \tag{15}
$$
Para $k=1,2,3$ se sustituyen respectivamente las cotas inferiores para $s$ que tienden a $1/2,1/4,1/8$ al tender $\rho$ a 2. Para $k\ge4$ basta $\tau\le1/4$. Así se emplea el hecho de que los valores que pueden durar mucho son menos numerosos. Para longitud menor que $L$ los exponentes son simplemente $2/3$ y $1/6$, respectivamente, por (7) y (14) con $M=1$.

**Un tramo de un paso seguido de producto cuadrado.** Si un valor $v$ va seguido por $v'\ne v$ con $vv'$ cuadrado, escribimos $v=d b^2,v'=d c^2$ con $d$ libre de cuadrados. Por (7) y $|v-v'|\ge\sqrt{dv}$ se tiene $d\ll v^{1/3}$. Conocido $u$, el número de $v$ con esta posibilidad es, pues,
$$
 \ll\sum_{d\ll u^{1/3}}(1+u^{1/6}/\sqrt d)\ll P^{1/3}. \tag{16}
$$
La estimación se aplica antes de elegir $v'$ y en particular cuando el tramo de $v$ tiene un solo paso.

## 8. Balance y conclusión

Elegimos primero $\rho$ suficientemente próximo a 2, y $R,L$ suficientemente grandes, todos fijos. Un tramo es corto si su longitud es menor que $L$. Se marca cada tramo de longitud uno que comience con producto no cuadrado y esté seguido por un tramo que comience con producto cuadrado. Por el §5.2, podemos transferir $1/4$ de ganancia de cada tramo marcado al siguiente. En todas las demás entradas con producto cuadrado la primera posición ya tenía esa ganancia. Así cada tramo con producto cuadrado recibe $1/4$, directamente o por transferencia. Si el primer tramo contado debiera recibir una transferencia del prefijo, se descuenta una sola pérdida de $1/4$ en el total.

La tabla da exponentes de opciones en base $P$ y ganancias en base $T$. En los marcados se ha restado ya la transferencia. Se omiten $o(1)$ y, en los costes de los tramos largos, $O(\rho-2)$.

| Entrada y tipo | Coste | Ganancia mínima |
|---|---:|---:|
| Producto no cuadrado, ordinario, corto sin marca | $2/3$ | $1-\varepsilon_R$ |
| Producto no cuadrado, ordinario, marcado | $1/3$ | $3/4-\varepsilon_R$ |
| Producto no cuadrado, ordinario, largo | $11/12$ | $1-\varepsilon_R+3/8$ |
| Producto no cuadrado, excepcional, corto sin marca | $1/6$ | $5/8$ |
| Producto no cuadrado, excepcional, marcado | $1/6$ | $3/8$ |
| Producto no cuadrado, excepcional, largo | $1/2$ | $3/4-2^{-L}$ |
| Producto cuadrado, corto | $1/6$ | $1/4$ |
| Producto cuadrado, largo | $1/2$ | $3/4-2^{-L}$ |

En los ordinarios largos se usan las pruebas de las posiciones 2 y 3. En los excepcionales largos con producto no cuadrado se usa (12). En los de producto cuadrado se usa (13). Para cada patrón completo se pueden sumar las ganancias porque se refieren a alturas distintas. La transferencia solo contabiliza el total.

En el límite $\rho\downarrow2$ y $R,L\to\infty$, cada ganancia es al menos $3/2$ veces el coste. Como $P=T^\lambda$ con $\lambda<3/2$, las elecciones fijas pueden hacerse de modo que quede en todas las filas un margen común $\delta>0$ en base $T$. Al especificar la fila antes de contar las opciones de cada tramo, (16) da la mejora indicada incluso si la condición de marca se refiere a un paso futuro. El número de sucesiones de filas es acotado para un número fijo de tramos.

Desde cada inicio en $[X,3X/2]$ tomamos los primeros $R$ tramos como prefijo, permitiendo truncar el primero por la izquierda, y después $l$ tramos completos. Para cada $l$ fijo caben antes de $2X$, pues por (6) la longitud de cada tramo es menor que $P$ y el ascenso por tramo es menor que $P^2$. Los primeros $R$ tramos tienen a lo sumo $P^{2R}$ descripciones. Así disponemos de suficientes saltos anteriores para cada inversión. Para el último tramo de la lista no necesitamos marcarlo, porque no se reclama transferencia hacia fuera.

Al sumar (8) sobre las descripciones y usar la tabla, con el posible descuento inicial, se obtiene
$$
 X/P\ll X T^{2R\lambda+1/4-l\delta+o(1)}.
$$
Se fija $l$ con $l\delta>2R\lambda+1/4+\lambda$ y se hace crecer $P$. La desigualdad es imposible. Esto prueba el teorema.

## 9. Versión con cambios de signo y límite del método

Supongamos solo la cota superior para $(V_i)_+$ y la variación de (1) restringida a pares $V_i,V_{i+1}>0$. En un contraejemplo, si $N(Y)$ es el primer índice con $U_{N(Y)}>Y$, para todo $\eta>0$ y valores arbitrariamente grandes de $Y$ habría al menos $Y^{1-\eta}$ inicios de tramos positivos hasta ese índice. Aquí un inicio se cuenta al pasar de un valor no positivo a uno positivo.

En efecto, si para todo $Y$ grande el número fuera menor, se trabaja hasta el primer cruce de $2X$ por $C_i$. Por (3) ese índice es a lo sumo $N(3Xa_1/q)$ para $X$ grande, y todos los saltos positivos hasta entonces son menores que $P$. Hay $\gg X/P$ récords distintos de $C_i$ en $[X,3X/2]$. Podemos tomar como alturas iniciales los puntos de partida de los pasos que superan por primera vez niveles espaciados $2P$ en $[11X/10,14X/10]$. Esos puntos de partida son distintos y están en $[X,3X/2]$. Descartamos los que tengan un salto no positivo en los $(R+l+2)P$ pasos siguientes, a lo sumo $O_{R,l}(P(1+X^{1-\eta}))=o(X/P)$. Queda la misma cota inferior de inicios distintos con suficientes pasos positivos. Si hay alturas iniciales pequeñas en términos del valor del salto, se usa que cualquier par positivo tardío con valores distintos satisface (7) y ambos valores tienden a infinito a lo largo de los cambios. Esto se sigue de la discreción de las raíces cúbicas y de la variación supuesta. Cada lista tiene cambios por (6), por lo que todas las estimaciones se aplican. Se obtiene la misma contradicción.

En la hipótesis general del problema solo se sabe $V_i=o(U_i)$. Esto no garantiza el tamaño ni la regularidad que necesita la tabla. Tampoco se sabe acotar los cambios de signo como en esta última variante.
