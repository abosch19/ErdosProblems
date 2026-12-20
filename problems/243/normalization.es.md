# Basta resolver el caso de suma uno

[Problema 243](README.es.md) · [English](normalization.md) · [Fracciones egipcias](lean/Erdos243/Egyptian.lean) · [Normalización en Lean](lean/Erdos243/Normalization.lean)

**Teorema.** Sean $r$ un racional positivo y $p_0<\cdots<p_{k-1}$ enteros positivos con $\sum_{i<k}1/p_i<r$. Se admite el prefijo vacío. La conjetura completa de Erdős 243 equivale a su restricción a sucesiones con suma exactamente $r$ que empiezan por ese prefijo.

En particular se puede fijar la suma en uno y exigir que el primer denominador supere cualquier cota fijada previamente. Si hubiese un contraejemplo, existiría uno con cada una de estas condiciones iniciales. Todos ellos podrían conservar, salvo un cambio de índice, la misma cola infinita.

## Cómo cambiar una suma sin modificar la cola final

Partimos de una sucesión $a$ que cumple las hipótesis. Reservamos el prefijo pedido. Sea $L$ su último denominador o cero. Queda por completar una suma $R=r-\sum_{i<k}1/p_i>0$ con denominadores mayores que $L$.

1. Desde $L+8$, añadimos fracciones con denominadores consecutivos mientras el resto sea estrictamente mayor que la siguiente fracción. La divergencia de la serie armónica da un primer denominador $B\ge L+8$ que no se ha usado y un resto $q$ con $0<q\le1/B$.
2. Elijamos una cola de la sucesión original con denominadores $\ge B$, razón entre términos sucesivos mayor que seis y suma $t<q$. Esto es posible por el crecimiento cuadrático y la convergencia. La suma $t$ es racional porque solo se han suprimido finitos términos.
3. Para escribir $q-t$ usamos el algoritmo voraz. Ante un resto $u/v>0$ con $Bu\le v$, tomamos $d=\lceil v/u\rceil\ge B$. El nuevo resto $(du-v)/(dv)$ tiene numerador no negativo menor que $u$. El proceso acaba. Como $7(du-v)\le v$, el denominador siguiente, si existe, es al menos $7d$.
4. Si $d$ aparece en la cola elegida, conservamos el término de la cola y en la expansión finita sustituimos
   $$\frac1d=\frac1{2d}+\frac1{3d}+\frac1{6d}.$$
   Ningún otro denominador de la cola pertenece a $(d,6d]$. Los intervalos $[d,6d]$ usados en pasos distintos de la expansión son disjuntos.
5. Ordenamos la unión de todos los denominadores. Solo se han añadido y retirado finitos términos. Se obtiene la suma pedida, sin duplicados. El límite y la conclusión de Sylvester se conservan al cambiar un prefijo finito.

Las dos piezas centrales son [`fill_below`](lean/Erdos243/Egyptian.lean) y [`prescribe_prefix`](lean/Erdos243/Normalization.lean). La prueba permite intercalar términos nuevos entre los primeros de la cola elegida. Para conservar un **bloque finito concreto** desde su primera posición, la [construcción binaria](notes/erdos-243-patrones.md) elige de otra forma el denominador inicial del bloque.

## Una formulación solo con enteros

Consideremos una sucesión $c_i$ de enteros positivos con $c_0=1$, tal que para todo entero $k>0$ se cumple $k|c_{i+1}-c_i|<c_i$ desde algún índice. Para $0\le i\le n$ pongamos $M_i=\prod_{j=i}^n c_j$.

Supongamos que para **cada** $n$ existen enteros no negativos $w_0,\ldots,w_n$ que cumplen
$$
 \begin{aligned}
 w_0&\equiv1\pmod{M_0},\\
 w_i+c_{i+1}&\equiv0\pmod{c_i} && (i\le n),\\
 w_i(w_i+c_{i+1})&\equiv c_iw_{i+1}\pmod{M_i} && (i<n).
 \end{aligned}
$$
La conjetura de Erdős equivale a que toda sucesión $c$ así definida sea finalmente constante. [`unit_residues_iff`](lean/Erdos243/Normalization.lean) verifica esta equivalencia. La condición $w_0\equiv1$ fija el mismo valor inicial a todas las profundidades. Las demás coordenadas pueden variar con $n$.

En efecto, al tomar $D_0=1$, se pueden realizar todas las divisiones $a_i=(D_i+c_{i+1})/c_i$ y $D_{i+1}=a_iD_i$ por el [criterio de compatibilidad](lean/Erdos243/Realization.lean). La [construcción inversa](lean/Erdos243/OrbitConverse.lean) da las colas $c_i/D_i$, el límite cuadrático y la monotonía estricta desde un índice. Si la recurrencia se cumple finalmente y $h_i=c_{i+1}-c_i$, entonces $h_{i+1}=a_i^2 h_i$ en esa cola. De ahí que $|h_i|/D_i$ sea no decreciente. Como $|h_i|=o(c_i)$ y $c_i/D_i\to0$, todos esos $h_i$ son cero. El recíproco resulta directamente de las dos ecuaciones de la órbita.

En la otra dirección, de una suma uno se obtienen $c_0=D_0=1$ y se toma $w_i=D_i$. La normalización anterior permite volver a la pregunta general. **Está pendiente demostrar la constancia final** a partir de las congruencias y la pequeñez relativa de los saltos.
