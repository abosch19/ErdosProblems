# Una segunda suma racional

[Volver al problema 243](README.es.md) · [English](companions.md) · [Teorema formal](lean/Erdos243/Companion.lean)

**Criterio equivalente verificado en Lean.** Se consideran las hipótesis originales de Erdős. Queda abierta la existencia general de los pesos del teorema.

Usamos $P_n=\prod_{j<n}a_j$, $P_0=1$ y $x_n=\sum_{i\ge n}1/a_i$. La condición de tamaño de los pesos enteros $b_n$ es

$$
\exists K\in\mathbb N\quad\forall n\ \text{suficientemente grande},
\qquad P_n|b_n|\le K a_n^2. \tag{1}
$$

## Teorema

Bajo las hipótesis del [problema 243](https://erdosproblemaday.com/problem/243), son equivalentes las afirmaciones siguientes.

1. Desde algún índice se tiene $a_{n+1}=a_n^2-a_n+1$.
2. Existen enteros $b_n$ que cumplen (1), distintos de cero para infinitos índices, tales que $\sum_{n\ge0} b_n x_{n+1}$ es racional.

Para todo peso que cumple (1) la serie converge absolutamente. La condición de soporte infinito es esencial, ya que cada $x_n$ es racional y cualquier suma finita lo sería también.

## Demostración

Escribimos la suma original como $p/q$ con $q>0$ y ponemos $D_n=qP_n$, $C_n=D_nx_n$, $h_n=C_{n+1}-C_n$. Los resultados de [Tails](lean/Erdos243/Tails.lean) y [State](lean/Erdos243/State.lean) dan

$$
C_n\in\mathbb Z_{>0},\quad
C_{n+1}=a_nC_n-D_n,\quad
\frac{C_{n+1}}{C_n}\to1,\qquad
h_{n+1}\equiv a_n^2 h_n\pmod{C_{n+1}}. \tag{2}
$$

**1. El resto está acotado al multiplicarlo por el producto anterior.** Por el límite de crecimiento y el dominio del primer término en cada cola, finalmente $x_{n+1}\le 2/a_{n+1}\le4/a_n^2$. Así, $P_n|b_n x_{n+1}|\le4K$. Para todo $j\ge0$ y todo $n$ suficientemente grande se tiene $P_{n+j}\ge 2^jP_n$. La comparación geométrica da convergencia absoluta y

$$
P_n\left|\sum_{i\ge n} b_i x_{i+1}\right|\le 8K.
$$

La estimación se verifica en [Weighted](lean/Erdos243/Weighted.lean).

**2. La racionalidad da una congruencia lineal.** Supongamos que la segunda suma vale $u/v$ con $v>0$. Definimos

$$
z_n=vD_n\sum_{i\ge n} b_i x_{i+1}.
$$

Entonces $z_0=qu$ y

$$
z_{n+1}=a_n z_n-v b_n C_{n+1}.
$$

Son enteros acotados, no nulos infinitas veces, pues si $z_n$ fuese finalmente cero la identidad anularía los $b_n$ desde algún índice. En particular $z_{n+1}\equiv a_nz_n\bmod C_{n+1}$.

**3. Un determinante se anula.** Combinando el cuadrado de esta congruencia con (2) obtenemos

$$
C_{n+1}\mid z_n^2 h_{n+1}-z_{n+1}^2 h_n.
$$

Como $z$ está acotada y $h_n=o(C_n)$, el valor absoluto del lado derecho es $o(C_{n+1})$. El determinante se anula finalmente. Si la recurrencia fallase, los $h_n$ serían finalmente no nulos. Elegimos un índice tardío $i$ con $z_i\ne 0$. Al dividir por $h_n h_{n+1}$ e iterar se obtiene

$$
z_i^2 h_n=z_n^2 h_i\qquad(n\ge i).
$$

Así $h_n$ estaría acotado, lo que fuerza la recurrencia por el [argumento de los bloques prohibidos](README.es.md). Esto prueba la implicación difícil. El paso modular está verificado en [Residues](lean/Erdos243/Residues.lean).

**4. Recíproco.** Si rige la recurrencia, $P_n/(a_n-1)$ es constante en una cola. La elección $b_n=a_n-1$ cumple (1). Como $a_{n+1}-1=a_n(a_n-1)$, el telescopado de $1/a_n=1/(a_n-1)-1/(a_{n+1}-1)$ da $x_{n+1}=1/(a_{n+1}-1)$ en esa cola. Por tanto $b_nx_{n+1}=1/a_n$ a partir de cierto índice. La segunda suma difiere de la original en un racional.

La [prueba formal del recíproco](lean/Erdos243/Companion.lean) obtiene primero la constancia de $C_n$ y deduce la misma identidad.

## Alcance

La existencia de pesos permitidos **con suma racional** es el paso pendiente. Por ejemplo, tomar $b_n=a_n-1$ desde el principio exigiría controlar $P_n/a_n$ para justificar (1). La conjetura no concede esa cota. Los antecedentes del método de colas y de los bloques están en las [referencias del problema](README.es.md).
