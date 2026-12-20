# Cambios forzados de los saltos en el problema 243

**Nota de trabajo sin revisión independiente.** Se obtiene una condición necesaria de variación local y una familia de casos del [problema 243 de Erdős](https://erdosproblemaday.com/problem/243). Ni el control de tamaño ni el de variación que aparecen en la conclusión se dan por supuestos en la conjetura general.

## 1. Enunciado observable

Sean $a_1<a_2<\cdots$ enteros positivos con $r_n=a_n^2/a_{n+1}\to1$. Pongamos
$$
 U_n=\prod_{i<n} r_i,\qquad V_n=U_{n+1}-U_n,\qquad z_+=\max(z,0).
$$
Supongamos que para algún $0\le\alpha<2/3$ se cumple
$$
 (V_n)_+\ll (\log(2+U_n))^\alpha. \tag{1}
$$
Consideremos exclusivamente los pares de índices consecutivos con $V_n,V_{n+1}>0$. Si en esos pares se cumple **una cualquiera** de las dos condiciones
$$
 \begin{split}
 (V_{n+1}^{1/3}-V_n^{1/3})_+&\longrightarrow0,\\
 (V_n^{1/3}-V_{n+1}^{1/3})_+&\longrightarrow0,
 \end{split} \tag{2}
$$
la racionalidad de $\sum_n 1/a_n$ implica la recurrencia final $a_{n+1}=a_n^2-a_n+1$. Las raíces cúbicas son reales. Se permite que no existan pares positivos tardíos. No hay condición de variación en un cambio de signo, ni cota inferior adicional para $V_n$.

Probamos algo más. En un contraejemplo que satisfaga (1), habría intervalos de índices $[u,w)$ de longitudes tendiendo a infinito con $V_i>0$ en todos ellos y con **ambos** promedios
$$
 \frac1{w-u}\sum_{i=u}^{w-2}(V_{i+1}^{1/3}-V_i^{1/3})_+,
 \qquad
 \frac1{w-u}\sum_{i=u}^{w-2}(V_i^{1/3}-V_{i+1}^{1/3})_+
 \tag{3}
$$
acotados inferiormente por una constante estrictamente positiva. Incluso se pueden exigir, en los mismos intervalos, incrementos enteros de una misma clase cuadrática en los estados de las colas.

## 2. Estados y pruebas en una altura

Usamos los estados de [Koizumi](https://arxiv.org/abs/2504.05933). Si la suma es racional de denominador $q$, entonces
$$
 D_n=q\prod_{j<n}a_j,\qquad C_n=D_n\sum_{j\ge n}1/a_j,\qquad h_n=C_{n+1}-C_n
$$
son enteros y
$$
 C_{n+1}=a_n C_n-D_n,\quad D_{n+1}=a_nD_n,\quad
 D_n(D_n+C_{n+1})=C_n D_{n+1}. \tag{4}
$$
La cola vale $1/a_n+O(1/a_n^2)$ desde que $a_{n+1}\ge a_n^2/2\ge2a_n$. Como $U_n=\exp(o(n))$, $D_n/a_n=(q/a_1)U_n$ y $a_n$ crece al menos geométricamente,
$$
 C_n=(q/a_1)U_n+o(1),\qquad h_n=(q/a_1)V_n+o(1),\qquad C_{n+1}/C_n\to1. \tag{5}
$$
Si $h_n=0$ en un índice tardío, $C_n\mid D_n$ y $C_{n+2}$ es un múltiplo de $C_{n+1}$ con cociente menor que $3/2$. La igualdad se propaga. Las colas pasan a ser $1/(a_n-1)$ y al restar resulta la recurrencia. En un contraejemplo, por tanto, $h_n\ne0$ finalmente y $C_n\to\infty$ por integridad.

Para un primo $p\mid C_j$, escribamos $S_0=0$, $S_t=\sum_{i=1}^t h_{j-i}$ y $x_t=-D_{j-t}$ en $\mathbb F_p$. Se sigue de (4) que
$$
 x_0=h_j,\qquad x_t(x_t+S_{t-1})=S_t x_{t-1}. \tag{6}
$$
En particular $h_{j-1}h_j$ es cuadrado módulo $p$. Usaremos también dos consecuencias más largas de (6). La idea de mirar varias posiciones de una repetición parte de la inversión modular empleada en [la criba de DotCSV](https://erdosproblemaday.com/submission/vn8hxe).

**Tres saltos.** Si $h_{j-2},h_{j-1},h_j$ son $d a^2,d b^2,d c^2$ con $a,b,c,d>0$ enteros y $p\nmid 2d$, entonces al menos uno de
$$
 b^4+4bc(a^2+b^2),\qquad b^4-4bc(a^2+b^2) \tag{7}
$$
es cuadrado módulo $p$. En efecto $x_1=\pm d b c$ y se toma el discriminante del segundo paso de (6), quitando el cuadrado $d^2$.

**Un cambio y una repetición.** Supongamos que hasta $j$ se han dado un salto $u>0$ seguido de $t$ saltos iguales a $v>0$, donde $t\ge2$. Escribamos $x=u/v$, y para $i\ge1$ definamos
$$
 N_i=-i(3i+4),\qquad
 A_t(x)=(t-1)(t+3)+4x,\qquad
 B_t(x)=-(t-1)(3(t-1)+4x). \tag{8}
$$
Para $p\nmid 2v$, al menos uno de los números
$$
 N_1,\ldots,N_{t-2},\ B_t(x),\ A_t(x) \tag{9}
$$
es cuadrado módulo $p$. Para verlo, si $x_{i-1}=v$ y $1\le i<t$, las dos raíces del paso $i$ son $v$ y $-iv$. Si se toma la segunda con $i\le t-2$, el discriminante del paso siguiente es $N_i v^2$. Si todas esas salidas son imposibles, se llega a $x_{t-1}=v$ o $-(t-1)v$. Los dos discriminantes del último paso son $v^2 A_t(x)$ y $v^2 B_t(x)$.

## 3. Un número absoluto de pruebas para toda razón cuadrada

Para un racional no nulo $z$ denotaremos por $[z]$ su clase en $\mathbb Q^*/\mathbb Q^{*2}$, escrito multiplicativamente.

**Lema 1.** Existe un entero absoluto $K\ge9$ tal que, para todo $x>0$ cuadrado racional distinto de $1$, hay un $2\le t\le K$ con
$$
 [A_t(x)]\notin \langle [N_1],\ldots,[N_{t-2}],[B_t(x)]\rangle. \tag{10}
$$

**Primera parte.** Hay solo un número finito de racionales positivos para los que (10) falla en todos los índices $t=5,6,7,8,9$. En efecto, para cada $t$ del conjunto, ese fallo da $e_t\in\{0,1\}$ y una constante $c_t$ entre los productos de subconjuntos de $N_1,\ldots,N_{t-2}$ tales que
$$
 c_t A_t(x) B_t(x)^{e_t}\in\mathbb Q^{*2}.
$$
Fijada una elección de los exponentes y constantes, el producto en los cinco índices, ahora como polinomio en $X$, es de grado entre 5 y 10 y carece de raíces múltiples. Las constantes $(t-1)(t+3)$ en los $A_t$ son todas distintas y al menos 32. Las de $3(t-1)+4X$ son todas distintas y a lo sumo 24. El modelo proyectivo liso de $Y^2=\prod c_t A_t(X) B_t(X)^{e_t}$ es, en consecuencia, una curva geométricamente irreducible de género al menos dos. Por el [teorema de Faltings y la fórmula del género hiperelíptico](https://math.mit.edu/~poonen/papers/current_events2020.pdf) tiene solo un número finito de puntos racionales. Hay un número finito de elecciones, lo que prueba la afirmación.

**Segunda parte.** Para cada $x$ fijo como en el lema, algún $t$ satisface (10). Buscaremos un primo de valoración impar en
$$
 A_t(x)=(t+1)^2+4(x-1)
$$
que sea mayor que $3t+4$ y que no aparezca en $B_t(x)$. Todos los primos divisores de los $N_i$ en (9) son menores. Como polinomios en $t$, $A_t(x)$ y $B_t(x)$ no tienen raíz común. En $t=1$ el primero vale $4x$, y en $t=1-4x/3$ vale $4x(4x-3)/9$. Ninguno se anula porque $x$ es cuadrado racional positivo. Podemos descartar los primos del resultante no nulo tras eliminar denominadores, y también los de los denominadores.

Si el polinomio cuadrático se descompone sobre $\mathbb Q$, escribimos $2\sqrt{1-x}=a/b$ en forma irreducible con $a,b>0$. Como $\sqrt{x}$ y $\sqrt{1-x}$ son catetos racionales no nulos con hipotenusa 1, se obtiene un triple pitagórico primitivo. Su hipotenusa es impar y al menos 5, y es el denominador reducido de cada cateto y de $2\sqrt{1-x}$. Luego $b\ge5$. Por el teorema de los primos en progresiones hay primos arbitrariamente grandes $p=b(t+1)+a$. Para tales primos $p>3t+4$ y la valoración en $A_t(x)$ es 1, ya que el otro factor $b(t+1)-a$ difiere en $2a$.

Si el polinomio es irreducible, tomemos un múltiplo entero fijo
$$
 R(T)=b(T+1)^2+c,\qquad b>0,\quad c\ne0.
$$
Para cualquier constante $J$ suficientemente grande en función de $b,c$ y todo $m$ grande, algún $2\le t\le m$ aporta al producto $\prod_{t=2}^m |R(t)|$ un primo mayor que $Jm$. Damos la prueba. El logaritmo del producto vale $2m\log m+O(m)$. Para $p\nmid 2bc$ el número de raíces módulo $p^l$, $l\ge1$, es $1+\chi(p)$, con $\chi$ el carácter cuadrático no principal asociado a $-bc$. Se ha usado el levantamiento de raíces simples. Los primos $p\le Jm$ de este tipo contribuyen al logaritmo a lo sumo
$$
 m\sum_{p\le Jm,\ p\nmid 2bc}\frac{(1+\chi(p))\log p}{p-1}
       +O(\pi(Jm)\log m)
 =(1+o(1))m\log m.
$$
Aquí se cuentan por cada potencia a lo sumo $(1+\chi(p))(m/p^l+1)$ soluciones hasta que $p^l>\max|R(t)|$. El término principal se obtiene por el teorema de los primos en progresiones con módulo fijo y suma parcial. Los primos de $2bc$ aportan $O_{b,c}(m+\log m)$. Para cada uno de ellos el número de raíces módulo $p^l$ está acotado en función de $b,c,p$. En efecto, se extrae la potencia común de $p$ en $b,c$. Si queda $p\mid b$ y $p\nmid c$ no hay raíces, y si queda $p\nmid b$ se resuelve una congruencia de cuadrado igual a una constante no nula de valoración fija. Una vez superada esa valoración, se extrae la mitad si es par y quedan a lo sumo cuatro clases de raíces de una unidad, con un número acotado de levantamientos. Las potencias menores dan una cota fija.

El logaritmo total no puede provenir solo de los primos $\le Jm$. Eligiendo $J$ tan grande que $|R(t)|<(Jm)^2$ para $2\le t\le m$ y $J>6$, obtenemos un primo mayor que $3t+4$ de valoración 1. Puede ser arbitrariamente grande al crecer $m$, por lo que podemos omitir los primos fijos antes excluidos. Esto prueba la segunda parte.

Para concluir tomamos el máximo de 9 y de un índice de la segunda parte por cada excepción pertinente de la primera. El argumento no proporciona un valor numérico práctico de $K$.

## 4. Imposición simultánea en una franja de alturas

**Lema 2.** Fijado $\epsilon>0$, para todo entero $B$ suficientemente grande hay módulos $m_1,\ldots,m_B$ coprimos dos a dos, de producto $M$ con
$$
 \log M\ll_\epsilon B^{1+\epsilon}\log B, \tag{11}
$$
que tienen las siguientes propiedades. En cualquier posición $j$ con $m_l\mid C_j$ y con los saltos involucrados no nulos y de módulo a lo sumo $B$,

* $h_{j-1}h_j$ es un cuadrado entero.
* En las circunstancias de (7), al menos uno de esos números es un cuadrado entero.
* No puede darse el patrón de (9) si $2\le t\le K$ y se verifica (10).

**Prueba.** Queremos que cada módulo tenga, para cada configuración imposible, un primo testigo. Para la primera prueba se pide que el producto no cuadrado sea no residuo. Para la segunda, si los dos números de (7) son no cuadrados (el cero cuenta como cuadrado), se pide que ambos sean no residuos. Esto es posible en el grupo de clases cuadráticas, ya que dos clases no triviales son independientes o iguales. Para la tercera prueba basta que todos los números de (9) sean no residuos. El signo real ya envía las clases de los negativos a $-1$. Cuando vale (10) su restricción al subgrupo de los negativos puede extenderse enviando también $[A_t(x)]$ a $-1$.

En cada caso hay una lista de longitud acotada absolutamente de racionales no nulos, de numeradores y denominadores $B^{O(1)}$. Las asignaciones compatibles a sus clases cuadráticas ocupan una proporción al menos $2^{-K-2}$ de las clases reducidas de un módulo $B^{O(1)}$. En efecto, se pueden sustituir por enteros de las mismas clases. Se toma como módulo 8 por el producto de los valores absolutos de esos enteros. Por reciprocidad cuadrática, los símbolos de Legendre se dan entonces por caracteres de Dirichlet en el grupo de unidades de ese módulo. Una combinación es principal exactamente cuando el producto es un cuadrado racional. Para la implicación no trivial, un primo impar con exponente impar permite cambiar el signo en una sola componente del módulo, manteniendo las otras por el teorema chino del resto. Para las clases $-1,2,-2$ basta trabajar módulo 8. Al descomponer el indicador de la asignación mediante los caracteres de una base, su media es por tanto $2^{-r}$ si el rango es $r$.

Por el [teorema de Siegel y Walfisz](https://mathworld.wolfram.com/Siegel-WalfiszTheorem.html), en el intervalo $[Y,2Y]$ con $Y=\exp(B^\epsilon)$ cada una de las pruebas tiene una proporción de primos testigos acotada inferiormente por una constante absoluta positiva para $B$ grande. En efecto, los módulos son a lo sumo una potencia fija de $\log Y$ y el error exponencial en $\sqrt{\log Y}$ absorbe la suma sobre sus clases. Estos primos tampoco dividen los denominadores ni los factores que hay que excluir en (6)–(9).

Tomemos $c\lceil\log B\rceil$ primos aleatorios de ese intervalo por cada $l$, uniformes e independientes, y formemos $m_l$ con su producto. Hay solo $B^{O(1)}$ pruebas, incluso contando los $B$ grupos, pues $K$ es fijo y los parámetros enteros de los patrones están acotados por $B$. Para $c$ grande, la probabilidad de fallar alguna prueba es $o(1)$ por la cota de unión. También es $o(1)$ la probabilidad de cualquier colisión de primos, por el teorema de los primos. Existe pues la elección requerida y satisface (11).

En consecuencia, en una sucesión de saltos positivos $\le B$ cuyo producto por parejas adyacentes es cuadrado y para la que los módulos vigilan las posiciones interiores relevantes, **después de cualquier cambio el nuevo valor dura menos de $K$ pasos**. Si durase al menos $K$, se aplicaría el lema 1 a $x=u/v$ y la tercera prueba en la posición del $t$-ésimo salto $v$.

## 5. Tres saltos casi iguales

**Lema 3.** Existe $\delta>0$ absoluto tal que si $a,b,c,d$ son enteros positivos, uno de los dos números de (7) es un cuadrado entero y las dos diferencias consecutivas entre las raíces cúbicas de $d a^2,d b^2,d c^2$ tienen módulo menor que $\delta$, entonces $a=b=c$.

**Prueba.** Si fuese falso habría ternas no constantes cuyas dos diferencias tienden a cero, incluso omitiendo el factor $d^{1/3}\ge1$. Por discreción $b\to\infty$. Pongamos $a=b+u$, $c=b+v$ y $k=\max(|u|,|v|)\ge1$. Por el teorema del valor medio $k=o(b^{1/3})$. La expresión con signo menos es negativa. La del signo más es
$$
 9b^4+8(u+v)b^3+(4u^2+8uv)b^2+4u^2vb.
$$
Su raíz positiva es
$$
 3b^2+\frac43(u+v)b+z+O(k^3/b),
 \qquad z=\frac{10u^2+20uv-8v^2}{27}.
$$
El error tiende a cero y la parte escrita pertenece a $\frac1{27}\mathbb Z$. Como la raíz es entera, el error debe anularse. Elevando al cuadrado y cancelando términos resulta
$$
 \frac4{81}(4v-5u)(4v^2-uv+4u^2) b=z^2. \tag{12}
$$
Si $4v=5u$ entonces $z=5u^2/6\ne0$, imposible. En otro caso el valor absoluto del primer miembro es $\gg k^2 b$ y el segundo es $O(k^4)$, también imposible. Esto prueba el lema.

## 6. Elección de las escalas

Suponemos ahora un contraejemplo con (1). Por (5), $(h_n)_+\ll(\log(2+C_n))^\alpha$. Necesitaremos productos libres de cuadrados $P$ arbitrariamente grandes tales que para un $\eta>0$ arbitrariamente pequeño pero fijo,
$$
 Q=\max_{p\mid P,\ p\text{ primo}}p\le P^{1/2+\eta},
 \qquad P\mid D_n\quad(n>P^2). \tag{13}
$$
Damos la prueba de esta selección, usada también en [la nota de DotCSV sobre cotas unilaterales](https://erdosproblemaday.com/submission/vn8hxe). Si $L_m=\operatorname{mcm}(q,a_1,\ldots,a_m)$, el cociente $D_{m+1}/L_m$ divide a $C_{m+1}$ al restar el prefijo. Cada vez que un término mayor que 1 no aporta un primo nuevo, el cociente se multiplica al menos por 2. Como $\log C_{m+1}=o(m)$, podemos elegir un primo nuevo por término salvo $o(m)$ términos. Descartamos los menores o iguales a $\sqrt m$ y ordenamos $p_1<\cdots<p_r$ los restantes, con $r=m-o(m)$. Sea $S_i=\sum_{j\le i}\log p_j$. Se tiene $S_r\ll 2^m$ por $a_{i+1}\le2a_i^2$ finalmente. Si $\log p_i>(1/2+\eta)S_i$ en todos los índices, entonces $S_i>S_{i-1}/(1/2-\eta)$ para $i\ge2$, contradictorio para $m$ grande. El producto hasta un índice de fallo es mayor que $\sqrt m$ y cumple (13).

Por $\alpha<2/3$ podemos elegir $\eta>0$ y
$$
 \beta>\alpha,\quad \ell=\beta(1/2+\eta),\quad
 \alpha+\ell<\gamma<1,\quad \gamma(1+\epsilon)<1
$$
con $\epsilon>0$. Observemos que $\ell>\alpha/3$. Para cada $P$ de (13) tomamos
$$
 T=P^{1/\beta},\quad X=\exp T,\quad B=\lfloor T^\gamma\rfloor.
$$
Entonces $Q\le T^\ell$ y los módulos del lema 2 tienen producto $M=\exp(o(T))$.

Sea $N$ el primer índice con $C_N>2X$. Existe porque $C_n\to\infty$. Todos los saltos positivos hasta entonces están acotados por $H=c_0 T^\alpha$ para una constante $c_0$ fija suficientemente grande. Es importante que solo usamos (1) **antes** del primer cruce. Además, $\log C_n=o(n)$ da $\max_{n\le P^2} C_n<X$ si $2\beta\le1$. Para no necesitar esa restricción usamos en general la siguiente cota más fuerte. De $(h_n)_+\ll(\log(2+C_n))^\alpha\ll\sqrt{C_n}$ se deduce $\sqrt{C_{n+1}}\le\sqrt{C_n}+O(1)$, luego $C_n=O(n^2)$ y $\max_{n\le P^2} C_n<X$ en todos los casos.

Por el teorema chino del resto hay bloques $Z+1,\ldots,Z+B$ con $m_i\mid Z+i$, repetidos con período $M$. Elegimos uno con $X<Z<Z+B<2X$. Sea $w$ el primer índice con $C_w>Z+B$ y $u$ el último antes de $w$ con $C_u\le Z$. Para $T$ grande, $u>P^2$, pues $C_{u+1}>Z$ y $H=o(X)$. Como $H=o(B)$, todos los saltos desde $u$ hasta $w-1$ tienen módulo a lo sumo $B$. Los extremos son positivos, y los saltos de dentro tienen ambos extremos en el bloque. Ningún salto es nulo en estos índices tardíos. Todas las alturas de $u+1$ a $w-1$ tienen un módulo de prueba.

La primera prueba del lema 2 en cada pareja obliga a que los saltos tengan el mismo signo y la misma parte libre de cuadrados. Por tanto
$$
 h_i=d b_i^2\in[1,H]\quad(u\le i<w),\qquad
 m=w-u>B/H\gg T^{\gamma-\alpha}. \tag{14}
$$
En particular $Q=o(m)$ y $H^{1/3}=o(m)$. Las pruebas segunda y tercera del lema 2 están disponibles en todas las ternas y repeticiones que terminan dentro del tramo, pues la posición final del salto correspondiente está entre $u+1$ y $w-1$.

## 7. Variación en ambas direcciones

La primera repetición de un mismo valor $v$ dentro de (14) tiene longitud menor que $Q$. Si durase al menos $Q$ pasos, como $H<P$ habría un primo $p\mid P$ que no divide a $v$. En las primeras $p$ alturas de esa progresión alguna sería divisible por $p$. Por (13) y (4), también la altura siguiente sería divisible por $p$, lo que contradice $p\nmid v$. Cada repetición posterior tiene longitud menor que $K$ por los lemas 1 y 2.

Pongamos $y_i=h_i^{1/3}$. Suprimamos la repetición inicial, de longitud $o(m)$, y dividamos los índices restantes en grupos consecutivos disjuntos de $K+2$ índices, salvo un resto final. En cada grupo hay alguna diferencia adyacente de módulo al menos $\delta$. En caso contrario, el lema 3 aplicado a cada terna, junto con la segunda prueba del lema 2, daría un grupo constante. Por tanto
$$
 \sum_{i=u}^{w-2}|y_{i+1}-y_i|\gg m,\qquad
 |y_{w-1}-y_u|\le H^{1/3}=o(m).
$$
La suma de las partes positivas y la de las negativas en valor absoluto son ambas $\gg m$, sumando y restando las dos expresiones. Como $h_i\ge1$, por (5) todos los $V_i$ del tramo son positivos para $T$ grande y $V_i^{1/3}=(a_1/q)^{1/3}y_i+o(1)$ uniformemente a partir de $u$. Esto demuestra lo afirmado sobre (3) y la contradicción con cualquiera de las condiciones de (2).

## 8. Alcance y variantes

Los bloques de (14) pueden obtenerse simultáneamente para cada una de las $\gg X/M$ apariciones de los módulos dentro de $[X,2X]$. En efecto, sus intervalos de primer cruce no se solapan para bloques separados por más de $2H$. Basta tomar, por ejemplo, apariciones alternas. Por tanto, en un contraejemplo con (1), para una sucesión de $X\to\infty$ se requiere en **cada** dirección una variación acumulada $\ge X^{1-o(1)}$ en los pares positivos de esas travesías. Se puede omitir el primer salto de cada travesía, cuyo coste en variación es $O(H^{1/3})=o(m)$, para que todas las alturas consideradas estén en $[X,2X]$.

En cambio, la sola convergencia $r_n\to1$ permite por tamaño tanto saltos superiores a (1) como variaciones frecuentes de ambas clases. No se ha excluido ese régimen.
