# Persistencia de primos y saltos de las fracciones reducidas

Nota de investigación sobre el [problema 243 de Erdős](https://erdosproblemaday.com/problem/243). Resultado parcial sin revisión independiente. Se trabaja directamente con los coeficientes racionales de la recurrencia. No se impone una velocidad de convergencia.

## Enunciado

Sean $a_n$ enteros positivos estrictamente crecientes y $\lambda_n=p_n/q_n$ racionales positivos en forma irreducible, con $\lambda_n\to1$ y
$$
 a_{n+1}=\lambda_n a_n^2-a_n+1/\lambda_{n+1}. \tag{1}
$$
Se puede empezar en cualquier índice suficientemente grande. Escribimos
$$
 t_n=q_n-p_n,\quad J_n=p_{n+1}-p_n,\quad R_N=\max_{n\le N}p_n,\quad x_+=\max(x,0).
$$

**Teorema.** Si $\lambda_n$ no es finalmente 1, se cumplen las dos condiciones
$$
 \limsup_{N\to\infty}
 \frac{\sum_{n<N}(J_n-2)_+}{\sqrt{R_N}}=\infty, \tag{2}
$$
$$
 \limsup_{N\to\infty}
 \frac{\sum_{n<N}(J_n-3)_++\#\{n<N:t_n<0,\ t_n\equiv5\pmod6\}}
 {\sqrt{R_N}}=\infty. \tag{3}
$$
En (3) basta contar los índices negativos indicados en los que, además, el denominador reducido $v_n$ de la cola es un múltiplo impar de 3 y $p_n\equiv2\bmod3$.

En particular, cualquiera de las siguientes hipótesis desde cierto índice fuerza $\lambda_n=1$ finalmente.

* $p_{n+1}-p_n\le2$. Basta, en particular, $q_n-p_n\le2$. Se permiten descensos arbitrarios y factores de cancelación sin cota previa.
* $p_{n+1}-p_n\le3$ y no hay $t_n$ negativos congruentes con 5 módulo 6. Por ejemplo, basta $0\le q_n-p_n\le3$.

La diferencia entre $p_n$ y el numerador sin reducir es importante. Un mismo factor común puede multiplicar los numeradores sin reducir de toda la cola, y ese factor puede aumentar en pasos sucesivos. La prueba no supone que se estabilice.

## 1. Identidad exacta y reducción

Como $a_n\to\infty$, (1) implica $a_{n+1}/a_n^2\to1$. Sea
$$
 v_n=a_np_n-q_n.
$$
Para $n$ grande, $v_n>0$ y $\gcd(p_n,v_n)=1$. Tenemos
$$
 \frac{p_n}{v_n}-\frac1{a_n}
   =\frac{q_n}{a_n v_n}=\frac{p_{n+1}}{v_{n+1}}.
$$
La segunda igualdad es (1), y $p_n/v_n=1/(a_n-1/\lambda_n)\to0$. Así, $p_n/v_n$ es exactamente la cola $\sum_{i\ge n}1/a_i$. En particular,
$$
 k_n=\gcd(q_n,a_n v_n)=\gcd(q_n,a_n^2),\qquad
 p_{n+1}=q_n/k_n,\qquad v_{n+1}=a_n v_n/k_n. \tag{4}
$$
La igualdad entre máximos comunes divisores usa $a_n v_n\equiv a_n^2p_n\bmod q_n$. Se deduce $J_n\le t_n$.

Recíprocamente, para la serie racional del problema original se toman sus colas reducidas $p_n/v_n$ y $q_n=a_np_n-v_n$. Entonces $\gcd(p_n,q_n)=1$ y (1) se deduce de la resta anterior. El crecimiento cuadrático da $a_n^2\sum_{i>n}1/a_i\to1$ y $a_n\sum_{i\ge n}1/a_i\to1$, de donde $q_n/p_n\to1$.

Trabajamos por contradicción bajo la hipótesis de que $\lambda_n$ no es finalmente 1. Si $p_n=1$ en un índice suficientemente grande, $q_n=1$ por convergencia, y (4) propaga $p_{n+1}=1$. Por tanto $p_n\to\infty$, pues si $p_n$ permaneciera acotado en una subsucesión, tendríamos $q_n=p_n$ en ella desde cierto índice por integridad y $q_n/p_n\to1$. Así $t_n\ne0$ finalmente. También
$$
 p_{n+1}\le q_n=(1+o(1))p_n,\qquad
 \max_{i\le j}p_i=\exp(o(j)),\qquad
 \prod_{i<j}k_i=\exp(o(j)). \tag{5}
$$
Para el producto basta multiplicar $k_i=(q_i/p_i)(p_i/p_{i+1})$ y usar $p_j\ge1$.

## 2. Cuánto tiempo permanece un primo

**Lema.** Si un primo $P$ divide a $v_i$ con exponente $e\ge1$ y su exponente disminuye en $v_{i+1}$, entonces $P^{e+1}\mid k_i$. En particular,
$$
 q_i\ge P^{e+1}p_{i+1}. \tag{6}
$$

En efecto, sea $f$ el exponente de $P$ en $a_i$. Como $P\nmid p_i$, cuando $e\ne f$ el exponente de $P$ en $q_i=a_i p_i-v_i$ vale $\min(e,f)$. El de $k_i$ es entonces a lo sumo $f$ y por (4) el de $v_{i+1}$ no disminuye. Cuando $e=f$, una disminución requiere que el exponente de $P$ en $k_i$ sea mayor que $f=e$, como se quería.

**Existencia de potencias grandes.** Hay índices $j$ arbitrariamente grandes en los que $a_j$ es coprimo con $v_j$ y con todos los multiplicadores anteriores. Para verlo, desde un índice inicial fijo $n_0$ ponemos
$$
 D_j=v_{n_0}\prod_{n_0\le i<j}a_i,\qquad
 L_j=\operatorname{mcm}(v_{n_0},a_{n_0},\ldots,a_{j-1}).
$$
El denominador reducido $v_j$ divide a $L_j$ por resta del prefijo y $D_j/v_j=\prod_{n_0\le i<j}k_i$. Por tanto $D_j/L_j\le\exp(o(j))$. Este último cociente se multiplica por $\gcd(a_j,L_j)$ en cada paso. Solo $o(j)$ de los primeros $j$ índices tienen ese máximo común divisor mayor que 1. Es el argumento de solapamiento de denominadores de [Bado](https://www.researchgate.net/publication/413940355_Prime-Support_Rigidity_and_Primitive_Pseudo-Greedy_Dynamics_Partial_Progress_on_Erdos_Problem_243).

En los índices coprimos considerados, $k_j=1$ y $a_j\mid v_{j+1}$. Sea $B=P^e$ la mayor potencia de primo que divide a $a_j$. Los primos $P$ elegidos son distintos para distintos índices, por lo que podemos suponer $P>17$. Además, $B\ge 2^{j/2}$ para $j$ grande. En efecto, $\log a_j\gg2^j$ al iterar $a_{i+1}\ge a_i^2/2$ desde un término mayor que 2, mientras que $\log a_j\le B\log B$ al contar los posibles primos distintos.

Escribimos
$$
 m_j=\min_{i\ge j+1}p_i,\qquad X=\frac{m_j PB}{8}.
$$
Se tiene $m_j\to\infty$ y
$$
 \max_{i\le j+1}p_i=o(X),\qquad \frac{\sqrt X}{P}
   =\sqrt{\frac{m_j B}{8P}}\longrightarrow\infty. \tag{7}
$$
Sea $N$ el primer índice con $p_N\ge X$. Para $j+1\le i<N$ se tiene $q_i<2X$, luego el exponente de $P$ en $v_i$ no puede bajar por primera vez de $e$ a menos de $e$, por (6). En efecto, una primera disminución exigiría $q_i\ge BP m_j=8X$. Por tanto $P\mid v_i$ y $P\nmid p_i$ para $j+1\le i\le N$. Por (5), $R_N=p_N=(1+o(1))X$.

## 3. Un intervalo de ascenso sin cancelaciones

Sea $l$ el último índice anterior a $N$ con $p_l\le 3X/5$. Existe por (7). El paso desde $l$ y todos los pasos posteriores hasta $N$ tienen $k_i=1$. En efecto, si $k_i\ge2$ darían $p_{i+1}\le(1+o(1))X/2<3X/5$, contradicción. En ese segmento
$$
 J_i=t_i,\qquad p_{i+1}=a_i p_i-v_i,\qquad v_{i+1}=a_i v_i. \tag{8}
$$
El ascenso neto es al menos $2X/5$. La presencia de 2 y de 3 en $v_i$ puede cambiar a lo sumo una vez por primo, solo de ausencia a presencia. Eliminamos los dos pasos de cambio si existen. Cada uno tiene tamaño absoluto $o(X)$ por $|t_i|=o(p_i)$. Entre los a lo sumo tres segmentos restantes hay uno de ascenso neto al menos $X/10$. En lo que sigue trabajamos en él. Las divisibilidades por 2 y 3 son constantes y las alturas $p_i$ evitan los múltiplos de $P$.

## 4. Prueba de (2)

Si $2\mid v_i$, las alturas son impares y los saltos pares. Todo bloque de pasos con $J_i\le2$ tiene ascenso neto a lo sumo $2P$, ya que no puede pasar por encima de un múltiplo impar de $P$ sin pisarlo. Si $2\nmid v_i$, los $a_i$ son impares por (8), y $t_i=(a_i-1)p_i-v_i$ es impar. Todo salto positivo $\le2$ vale entonces 1 y el ascenso neto de tal bloque es a lo sumo $P$.

Cortamos en los pasos $J_i\ge3$. Si $S=\sum_{i<N}(J_i-2)_+$, hay a lo sumo $S$ cortes y la suma de las subidas de los cortes es a lo sumo $3S$. Por tanto
$$
 X/10\le 2P(S+1)+3S.
$$
Por (7), $S/\sqrt{R_N}$ es no acotado a lo largo de los índices elegidos. Esto prueba (2).

## 5. Prueba de (3)

En el segmento del §3 cortamos ahora en los pasos $J_i\ge4$ y en los de $t_i<0$, $t_i\equiv5\bmod6$ con $v_i$ múltiplo impar de 3 y $p_i\equiv2\bmod3$. Mostraremos que cada bloque restante tiene ascenso neto a lo sumo $100P$.

**Si $2\mid v_i$**, otra vez el mayor salto positivo disponible es 2, y sirve el §4.

**Si $2\nmid v_i$ y $3\mid v_i$**, las alturas solo tienen residuos 1 y 2 módulo 3. Un cambio de 2 a 1 necesitaría un salto congruente con 2 módulo 3. Los positivos disponibles son 1 y 3, y todos los saltos son impares. Así un cambio de 2 a 1 sería uno de los cortes negativos. Solo puede quedar un cambio de 1 a 2. En cada parte de residuo fijo las subidas son de tamaño 3 y no se puede saltar un múltiplo de $P$ de ese residuo. Estos múltiplos están separados por $3P$. De aquí una cota $6P+3$ incluyendo el paso de cambio.

**Si $2\nmid v_i$ y $3\nmid v_i$**, los únicos saltos positivos disponibles son 1 y 3. Dos saltos consecutivos de tamaño 3 son imposibles. En efecto, en un paso de tamaño 3, si $p_i\equiv0\bmod3$ entonces $p_{i+1}\equiv-v_i\ne0\bmod3$, contradicción. Por tanto podemos poner $x_i=v_i/p_i$ en $\mathbb F_3$. Por (8) se tiene $a_i\equiv1+x_i$ y $x_{i+1}=x_i(1+x_i)$. Los dos valores no nulos, 1 y 2, llegan a cero en a lo sumo dos pasos, imposible.

Consideremos ahora los niveles enteros $Z$ con
$$
 Z\equiv0\pmod P,\qquad Z\equiv36\pmod{85}.
$$
Aparecen cada $85P$. Supongamos que en un bloque se supera por primera vez uno de estos niveles situado más de 3 unidades por encima del inicio. No se puede pisar $Z$. El salto que cruza tiene que ser $t_i=3$, desde $p_i=Z-1$ o $Z-2$. Hay un paso precedente dentro del bloque y, por tratarse del primer cruce, $p_{i-1}\le Z-1$. De aquí $t_{i-1}\ge -1$. Como es impar y no puede ser 3, vale $1$ o $-1$.

Por (8) se cumple
$$
 v_{i-1}^2\equiv t_{i-1}t_i\pmod{p_i}. \tag{9}
$$
En efecto, $v_{i-1}\equiv a_{i-1}p_{i-1}$, $p_{i-1}\equiv-t_{i-1}$ y $v_i=a_{i-1}v_{i-1}\equiv-t_i$ módulo $p_i$. Pero $Z-1$ es múltiplo de 5 y $Z-2$ de 17. Ni $3$ ni $-3$ es cuadrado módulo 5 o módulo 17. Esto contradice (9). Por tanto el ascenso neto de este bloque no supera $85P+3$.

Para terminar, sea $S'$ el numerador de (3) con el recuento restringido anunciado. Hay a lo sumo $S'$ cortes y la suma de sus contribuciones positivas es a lo sumo $4S'$. Así
$$
 X/10\le100P(S'+1)+4S'.
$$
De nuevo (7) prueba la divergencia del límite superior.

## 6. Qué sucedería si los saltos positivos no superasen 3

Supongamos que no hay recurrencia final pero $J_i\le3$ para todo $i$ grande. Además de los descensos exigidos por (3), aparecen restricciones sobre la factorización de los denominadores. Ponemos $m(j)=\min_{i\ge j}p_i$.

**Dos primos simultáneos.** Existe una constante $C$ de la trayectoria tal que para todo $j$ grande y cualesquiera dos primos distintos $P>17$, $r>3$ con $P^e r^f\mid v_j$, $e,f\ge1$, se cumple
$$
 m(j)\min(P^{e+1},r^{f+1})\le C(p_j+Pr). \tag{10}
$$

Si la razón entre los dos miembros sin $C$ fuera no acotada, podríamos tomar $j\to\infty$ con $X=m(j)\min(P^{e+1},r^{f+1})/8$ y $p_j+Pr=o(X)$. Desde $j$ hasta el primer cruce de $X$ posterior a $j$, los dos primos persisten por (6). Repetimos el §3 en ese intervalo. Si 2 está presente o si 2 y 3 están ausentes, el argumento del §5 ya acota el ascenso del segmento por $100P$, sin utilizar ningún corte negativo. Si 3 está presente, las alturas son coprimas con $3Pr$. El teorema chino del resto da un entero $z$ con
$$
 3\mid z,\qquad P\mid z+1,\qquad r\mid z+2.
$$
Estos bloques de tres enteros consecutivos, todos prohibidos, se repiten con período $3Pr$. Ningún salto de subida de tamaño a lo sumo 3 los puede atravesar. También en este caso el ascenso es $O(Pr)=o(X)$, contradiciendo el §3.

**Ningún primo salvo quizá 3 puede permanecer para siempre en $v_j$.** Para el 2 basta el §4, pues cuando 2 está presente todos los saltos del segmento sin cancelaciones son pares. Para un primo fijo $r>3$ que persistiera, volvemos a elegir $P$ y $X$ del §2, con $P\ne r$. La prueba anterior solo necesita que $r$ esté presente en el segmento, y $Pr=o(X)$ por (7). No es necesario que el exponente inicial de $r$ sea grande.

**Escasez de factores pequeños.** Para cada constante $A>0$, todos salvo $o(n)$ de los índices $i\le n$ satisfacen
$$
 \text{cada primo divisor de }a_i\text{ supera }\exp(A n). \tag{11}
$$
En particular, los índices $i$ para los que $a_i$ tiene algún factor primo $\le \exp(Ai)$ tienen densidad cero.

Para probarlo, $p_i\le 4n$ y $q_i\le8n$ para $i\le n$ y $n$ grande, por la cota de los saltos y la convergencia de $\lambda_i$. Descartamos los $o(n)$ índices que no aportan exclusivamente primos nuevos, como en el §2. Los restantes multiplicadores son coprimos dos a dos. A lo sumo $4\sqrt n$ de ellos tienen algún factor primo $\le4\sqrt n$. Todo primo $s>4\sqrt n$ introducido en uno de los índices restantes divide a $v_{n+1}$, porque su desaparición exigiría $q_i\ge s^2$ en un paso intermedio.

Ordenemos los primos así introducidos que están en $(4\sqrt n,\exp(An)]$. Para dos consecutivos $r<P$, (10) con $j=n+1$ y exponentes 1 da $m(n+1)r^2\le C(p_{n+1}+Pr)\le 2CPr$ para $n$ grande. Luego $P/r\ge m(n+1)/(2C)\to\infty$. En el intervalo considerado caben por tanto a lo sumo
$$
 1+\frac{An}{\log(m(n+1)/(2C))}=o(n)
$$
de estos primos. Cada uno pertenecía a un único multiplicador de los que no descartamos. Esto prueba (11).

La condición (11) por sí sola no contradice el tamaño de $a_i$, cuyo logaritmo es del orden de $2^i$.

## Verificación local

El archivo de comprobación que acompaña a esta nota enumera 318 019 transiciones reducidas del §1, incluidas 27 531 disminuciones de exponentes de primos. También comprueba directamente 615 posibilidades locales de cruce usando (8) módulo 3, 5 y 17. Estas pruebas finitas permiten detectar errores en las identidades y los residuos. No verifican los pasos asintóticos.

## Qué queda pendiente

Las identidades de colas y el uso de primos persistentes se relacionan con [Koizumi](https://arxiv.org/abs/2504.05933) y [Cook, §§7 y 12](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf). Aquí se usan intervalos sin cancelaciones obtenidos al alcanzar un nivel por primera vez, sin exigir que el factor de cancelación esté globalmente acotado.

La convergencia $\lambda_n\to1$ implica $t_n=o(p_n)$. No implica por tamaño que las sumas de (2) o (3) sean pequeñas. Queda por excluir que las congruencias y (1) admitan una trayectoria infinita con las dos divergencias. La nota no afirma que exista tal trayectoria.
