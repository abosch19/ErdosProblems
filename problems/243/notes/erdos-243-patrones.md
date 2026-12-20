# Qué patrones finitos de saltos son posibles

[Problema 243](../README.es.md) · [Grados](erdos-243-grados.md) · [Ejemplo local](erdos-243-local.md) · [Cálculos](../checks/verificar-243-patrones.py)

**Borrador pendiente de revisión independiente.** Los apartados sobre la distribución de primos y la inserción de un prefijo se demuestran en papel. Los enlaces a Lean identifican las partes formalizadas. Todas las sucesiones construidas aquí satisfacen la recurrencia de Sylvester a partir de un índice.

## 1. Resultado

Sea $b_0,\ldots,b_{m-1}$ una lista finita no vacía de enteros no nulos, de cualquier signo. Pongamos $z_0=0$ y $z_{i+1}=z_i+b_i$. Fijemos un entero $k\ge1$.

**Teorema.** Hay una constante $L$ tal que, para todo entero $X$ suficientemente grande, existen enteros $A,r$ y una sucesión estrictamente creciente de enteros positivos $a_n$ con
$$
 0<r<(\log X)^L,\qquad
 \frac{a_{n+1}}{a_n^2}\longrightarrow1,\qquad
 \sum_{n\ge0}\frac1{a_n}\in\mathbb Q.
$$
Para $0\le i\le m$, el numerador **reducido** de la cola que empieza en $a_i$ es el primo
$$
 C_i=A+r^k z_i\in[X/2,X].
 \tag{1}
$$
Se puede exigir que $a_0$ sea arbitrariamente grande. Otra opción es tomar $a_0\asymp X^{m+1}$ para la lista fija. Los saltos son exactamente $r^k b_i$, incluidas las vueltas a una altura ya visitada.

Si se permite trasladar el bloque a posiciones $s,\ldots,s+m$, se puede prescribir a la vez la suma racional positiva, un prefijo estrictamente creciente de enteros positivos cuya suma de recíprocos sea menor y una cota inferior arbitraria para $s$.

Por ejemplo, con $k=2$ cualquier lista finita de saltos cuadrados positivos se puede reproducir mediante saltos cuadrados. La magnitud del factor común depende de la construcción. Para exigir que $r$ sea múltiplo de un entero fijo $h>0$ basta usar los polinomios $z_i(ht)^k$ en el apartado 4 y aumentar $L$.

## 2. Criterio aritmético para una lista de alturas

Prolonguemos la lista de saltos con $b_m=1$ y llamemos $N=m+1$. La altura $C_N$ será auxiliar. Pongamos $C_i=C_N$ para $i\ge N$. Por ahora los $C_i$ pueden ser enteros positivos cualesquiera. Buscamos
$$
 a_i=\frac{D_i+C_{i+1}}{C_i}\in\mathbb N,\qquad D_{i+1}=a_iD_i.
 \tag{2}
$$
Sea $M_i=\prod_{j=i}^N C_j$. Es suficiente encontrar residuos enteros $w_i$ con
$$
 \begin{aligned}
 C_i&\mid w_i+C_{i+1} && (0\le i\le N),\\
 w_i(w_i+C_{i+1})&\equiv C_iw_{i+1}\pmod{M_i} && (0\le i<N).
 \end{aligned}\tag{3}
$$
En efecto, tomamos $D_0\equiv w_0\bmod M_0$ positivo y tan grande como sea necesario. Si $D_i\equiv w_i\bmod M_i$, la primera condición de (3) permite definir $a_i$. De la segunda,
$$
 C_i(D_{i+1}-w_{i+1})\equiv0\pmod{C_iM_{i+1}}.
$$
Al dividir ambos lados **y el módulo** por $C_i$ queda la hipótesis para el índice siguiente. Esta operación es válida aunque $C_i$ tenga factores comunes con $M_{i+1}$. Llegamos a $C_N\mid D_N$, y la divisibilidad se conserva en adelante. Recíprocamente, toda solución de (2) da (3) tomando $w_i=D_i$.

El [teorema `compatible_iff`](../lean/Erdos243/Realization.lean) en Lean demuestra este criterio para alturas generales. En la misma biblioteca, `fixed_start_iff` demuestra la versión infinita. Dadas alturas positivas con $C_{i+1}/C_i\to1$ y un entero $d>0$, existe una órbita entera con $D_0=d$ si y solo si para **cada** $N$ hay residuos que cumplen (3) y $w_0\equiv d\bmod M_0$. Para esta versión se usa el valor real de $C_{N+1}$ en la frontera, sin prolongar la lista con una constante.

Cuando los $C_i$, $0\le i\le N$, son coprimos dos a dos, basta resolver para cada $j<N$ una columna desde $j$ hasta $0$ módulo $C_j$, con valor $-C_{j+1}$ en $j$. El [criterio de columnas](../lean/Erdos243/Realization.lean) en Lean incluye la construcción de la sucesión infinita a partir de estas soluciones.

## 3. Una cadena algebraica para cada altura repetida

Sea $v$ uno de los valores distintos entre $z_0,\ldots,z_N$. Construimos enteros algebraicos $u_0,\ldots,u_N$, dependientes de $v$, tales que $u_N=0$ y
$$
 u_i(u_i+z_{i+1}-v)=(z_i-v)u_{i+1}\qquad(i<N).
 \tag{4}
$$
En cada visita $z_i=v$ con $i<N$ exigimos $u_i=v-z_{i+1}\ne0$. Hasta la última de esas visitas, inclusive, exigimos además
$$
 2u_i+z_{i+1}-v\ne0.\tag{5}
$$
Después de la última visita con $i<N$ ponemos todos los valores iguales a cero. Si la única visita es la terminal, basta la cadena nula.

En una visita la elección indicada resuelve (4) para cualquier sucesor y satisface (5). Consideremos el tramo que precede a esa visita $j$, hasta la visita anterior, excluida, o hasta el inicio. Si hay un paso, la ecuación en $j-1$ es $u_{j-1}^2=(z_{j-1}-v)u_j\ne0$. Tiene dos raíces simples no nulas. En cada paso anterior del tramo se dispone de al menos dos posibles valores distintos no nulos de $u_{i+1}$, cada uno con su continuación. El discriminante
$$
 (z_{i+1}-v)^2+4(z_i-v)u_{i+1}
$$
se anula para a lo sumo uno de ellos. El otro da dos raíces simples no nulas. Se obtiene así una cadena coherente hasta el principio del tramo. La visita anterior permite reiniciar el argumento. Las ecuaciones son mónicas al retroceder, lo que prueba la integridad algebraica.

## 4. Primos y elevación de las congruencias

Tomemos una extensión de Galois finita $F/\mathbb Q$ que contenga todas las cadenas elegidas. Entre los primos que se descomponen completamente en $F$ descartamos los que dividen las normas de los elementos no nulos de (5). El conjunto restante tiene densidad natural relativa $1/[F:\mathbb Q]$ entre los primos por [Chebotarev, teorema 28.9 y observación 28.12](https://math.mit.edu/classes/18.785/2017fa/LectureNotes28.pdf#page=6). Por el teorema de los números primos, los que se hallan en $[X/2,X]$ representan una proporción acotada inferiormente por una constante positiva de todos los primos hasta $X$.

Para los valores distintos de $v$, los polinomios $P_v(t)=vt^k$ tienen el mismo término independiente. El [teorema 5 de Tao y Ziegler](https://arxiv.org/pdf/1409.1327#page=5) aplicado al conjunto anterior da $A$ y $0<r<(\log X)^L$ con todas las alturas $C_i=A+r^kz_i$ en ese conjunto. Esto incluye $i=N$. Para $X$ grande, $R=r^k<X/2$.

Fijemos $p=A+Rv$. Reducimos (4) al cuerpo residual $\mathbb F_p$ mediante un primo de $F$ sobre $p$. Como $C_i\equiv R(z_i-v)\bmod p$, los residuos $U_i=Ru_i$ cumplen
$$
 U_i(U_i+C_{i+1})=C_i U_{i+1}\quad\text{en }\mathbb F_p.
$$
Además $U_i=-C_{i+1}$ en cada visita no terminal y $2U_i+C_{i+1}\ne0$ hasta la última visita no terminal.

Sea $e$ el número de veces que aparece $p$ entre $C_0,\ldots,C_N$, contando repeticiones. Elevamos la cadena a módulo $p^e$, de derecha a izquierda. El tramo de ceros se conserva literalmente. Dado el sucesor elevado $W$, el polinomio $f(t)=t(t+C_{i+1})-C_iW$ tiene la raíz simple $U_i$ módulo $p$. Si $p^b\mid f(t)$ con $b\ge1$, elegimos $s$ resolviendo
$$
 f(t)/p^b+s f'(t)\equiv0\pmod p.
$$
Entonces $p^{b+1}\mid f(t+p^bs)$. Esto incluye las visitas previas al mismo primo. Si $p$ solo aparece al final, toda la cadena es cero.

El teorema chino del resto, aplicado coordenada a coordenada a las potencias de primos distintos, da $w_i$ módulo $M_0$. Las ecuaciones cuadráticas se cumplen módulo $M_0$, luego también módulo $M_i$. Las visitas dan la primera condición de (3), incluida la terminal pues $w_N=0$ y $C_{N+1}=C_N$. El apartado 2 completa la parte aritmética.

Como ejemplo, el [programa de verificación](../checks/verificar-243-patrones.py) construye las alturas $(241,277,241,313,241,277,313)$, con altura auxiliar $349$ o $277$. Los seis saltos son $6^2(1,-1,2,-2,1,1)$. La segunda elección también repite la altura auxiliar. El cálculo comprueba las elevaciones y cada división entera.

## 5. Comprobación de las colas

Elijamos $D_0$ en la progresión obtenida, mayor que $6\max C_i$. Entonces $D_i$ crece y $a_{i+1}/a_i>D_i/C_{i+1}>6$. En (2),
$$
 \frac{C_i}{D_i}-\frac{C_{i+1}}{D_{i+1}}=\frac1{a_i}.
$$
El cociente $C_i/D_i$ tiende a cero. Desde $N$, $a_i=1+D_i/C_N$ y $a_{i+1}=a_i^2-a_i+1$. Esto prueba la racionalidad y el límite. Para $i<N$ los primos $C_i,C_{i+1}$ son distintos. Por (2), $D_i\equiv-C_{i+1}\bmod C_i$, luego la fracción ya está reducida. La altura auxiliar evita perder la última altura solicitada al pasar a la parte constante. Si $M_0\le D_0<2M_0$, el orden de $a_0$ es $X^N$.

Más generalmente, escribiendo $d_i=C_{i+1}/C_i$ se tiene
$$
 \frac{a_{i+1}}{a_i^2}=\frac1{d_i}-\frac1{a_i}+\frac{d_{i+1}}{a_i^2}.
$$
En el bloque, $a_i^2/a_{i+1}=1+R b_i/C_i+O(1/a_i)$ para $i<N$. En [OrbitConverse.lean](../lean/Erdos243/OrbitConverse.lean) se prueba que toda órbita entera positiva de (2) con $d_i\to1$ da el límite, las colas racionales y la monotonía estricta desde algún índice, incluso sin suponer alturas acotadas.

## 6. Prescribir la suma sin interrumpir el bloque

Fijemos la suma racional positiva deseada y un prefijo permitido. Sea $b$ su último denominador, o $0$ para el prefijo vacío. Mientras la suma que falta sea mayor que $1/(b+1)$, añadimos $1/(b+1)$ y avanzamos $b$ una unidad. La divergencia de la serie armónica garantiza que se llega a un resto positivo $\le1/(b+1)$.

Aplicamos al resto la expansión egipcia voraz, dejando sin escribir su última fracción $1/q$. Para un resto $a/c>0$ se toma $d=\lceil c/a\rceil$. El numerador del nuevo resto antes de reducir es $ad-c<a$. Así termina el proceso, y los denominadores aumentan estrictamente porque, después de $1/d$ con $d\ge2$, el resto es menor que $1/(d(d-1))$. Si $d=1$, el resto inicial era exactamente uno. Por tanto $q$ supera todos los denominadores ya escritos. Se fija $q$ antes de elegir $X$.

Escribamos $C=C_0$, $M=M_0$. El entero $M$ es impar y coprimo con $q$ para $X$ grande. Tomemos $2^h>C$ y luego $t$ arbitrariamente grande con $2^{t-h}>4M$. Podemos elegir $d$ impar en $[2M,4M]$ tal que
$$
 D_0=qd\,2^t\equiv w_0\pmod M.
$$
En efecto, el factor $q2^t$ es invertible módulo $M$ y se impone la paridad módulo dos. Sea $1\le k'\le2^h$ con $k'd\equiv C\bmod 2^h$. El entero $\ell=(k'd-C)/2^h$ satisface $0<\ell<d$. Tenemos
$$
 \frac1q-\frac C{D_0}
 =\frac{2^t-k'}{q2^t}+\frac{\ell}{qd\,2^{t-h}}.
 \tag{6}
$$
Expandimos los dos numeradores en base dos. Los denominadores son $q$ por potencias de dos o $qd$ por potencias de dos, todos mayores que $q$, distintos porque $d>1$ es impar. El mayor no supera
$$
 \max(q2^t,qd\,2^{t-h})<D_0/C<a_0.
$$
Los ordenamos antes del bloque. En $2^t-k'$ están presentes al menos los $t-h$ bits de posiciones $h,\ldots,t-1$. El bloque empieza tan tarde como se quiera y ninguna de sus colas cambia. Esto demuestra la variante con suma prescrita.

## 7. Todas las columnas pueden tener grado máximo

Para $j<m$ consideremos las ecuaciones del [problema de inversión](erdos-243-grados.md)
$$
 Y_j=b_j,\qquad Y_i(Y_i+z_j-z_{i+1})=(z_j-z_i)Y_{i+1}\quad(i<j).
 \tag{7}
$$
Multiplicar todos los saltos por un racional no nulo multiplica todas las incógnitas por el mismo factor, preservando los grados. Las soluciones de las congruencias de (2) dan $Y_i=-D_i$ módulo $C_j$ para los saltos escalados, pues $-D_j\equiv C_{j+1}-C_j\bmod C_j$.

**Lema de grado.** Sea $p$ primo. Supongamos $y_n=h\in\mathbb Z$, $p\nmid h$ y
$$
 y_i(y_i+p u_{i+1})=p u_i y_{i+1},\qquad u_i\in\mathbb Z,\quad p\nmid u_i\quad(i<n)
$$
con $u_n$ entero cualquiera. Toda solución en un cuerpo de característica cero tiene $[\mathbb Q(y_0):\mathbb Q]=2^n$. [Demostración formal](../lean/Erdos243/Degree.lean).

En efecto, $y_0\ne0$ porque el cero se propagaría hasta $h$. Para $x=p/y_0$, definamos $P_0=Q_0=1$ y
$$
 P_{i+1}(X)=P_i(X)\big(P_i(X)+u_{i+1}Q_iX^{2^i}\big),\qquad Q_{i+1}=u_iQ_i^2.
$$
Por inducción, $P_i(0)=1$, $\deg P_i<2^i$, $p\nmid Q_i$ y $y_i Q_i x^{2^i}=pP_i(x)$. El polinomio $hQ_n X^{2^n}-pP_n(X)$ es de Eisenstein en $p$. Como $\mathbb Q(x)=\mathbb Q(y_0)$, se obtiene el grado indicado.

Ahora elijamos $b_i=3^m T+3^{m-1-i}$ para $0\le i<m$, con $T$ entero positivo. Al dividir (7) por la escala $3^{m-1-j}$ en todas las longitudes y variables, el salto final es una unidad módulo tres y cada desplazamiento $z_j-z_i$ para $i<j$ tiene valoración exactamente uno. En la suma de saltos que lo forma, solo el último sumando alcanza esa valoración. El lema da grado $2^j$ en **cada** columna. Las ramas positivas existen porque los saltos son positivos. El cociente entre el mayor y el menor salto puede acercarse tanto a uno como se desee al crecer $T$.

También podemos tomar $b_i=(3^m T+3^{m-1-i})^2$ y $k=2$. Tras dividir por $3^{2(m-1-j)}$, los desplazamientos tienen valoración dos. Para $j\ge1$ las dos opciones en $j-1$ son raíces enteras de valoración uno, ya que el producto de los dos últimos saltos es cuadrado. Dividimos las variables hasta $j-1$ por tres. Las ecuaciones que quedan tienen la forma del lema con $p=3$, $n=j-1$ y $u_i$ igual al desplazamiento ya escalado dividido por nueve. Toda rama tiene grado $2^{j-1}$.

## 8. Qué sigue abierto

El teorema produce bloques consecutivos de longitud arbitraria en sucesiones que satisfacen todas las hipótesis de Erdős. El numerador inicial, la progresión de denominadores admisibles y el punto de comienzo del bloque pueden depender de su longitud. No hemos producido una sucesión que contenga infinitos bloques de este tipo. Una deducción de grado bajo basada en las solas congruencias de un bloque finito tendría que incorporar hipótesis adicionales, por ejemplo una relación cuantitativa entre la longitud del bloque y el tamaño de las alturas.
