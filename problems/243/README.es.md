# Erdős 243 · Sumas racionales de recíprocos

[Índice](../../README.es.md) · [English](README.md) · **Español** · [Resumen en PDF](output/pdf/resumen.pdf)

**Problema abierto.** Lean ha verificado el criterio de incrementos acotados en ambos sentidos. La estimación que permitiría aplicar el criterio en general sigue pendiente.

## Pregunta

Sea $(a_n)_{n\ge 0}$ una sucesión estrictamente creciente de enteros positivos tal que

$$
\lim_{n\to\infty}\frac{a_{n+1}}{a_n^2}=1,
\qquad \sum_{n\ge 0}\frac{1}{a_n}\in\mathbb Q.
$$

¿Existe un $N$ tal que $a_{n+1}=a_n^2-a_n+1$ para todo $n\ge N$? [Enunciado de Erdős](https://erdosproblemaday.com/problem/243) · [Informe de avances](https://erdosproblemaday.com/report/243).

La versión con enteros no nulos admite un prefijo finito de términos negativos. [Lean verifica la equivalencia](lean/Erdos243/Catalogue.lean) entre esa versión, la de enteros positivos y la que usa sumabilidad en $\mathbb Q$ en [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/243.lean).

## Basta tratar la suma uno

La [normalización](normalization.es.md) permite fijar de antemano cualquier suma racional positiva e incluso cualquier prefijo admisible de denominadores. Solo se modifica una parte finita de la sucesión. [Lean](lean/Erdos243/Normalization.lean) también verifica la equivalencia con un problema de congruencias en el que ambos valores iniciales son uno.

## El criterio verificado

Escribimos $P_n=\prod_{j<n}a_j$ con $P_0=1$, y $W_n=P_n/a_n$. Bajo las dos condiciones anteriores y la monotonía y positividad indicadas,

$$
\begin{aligned}
&\exists N\ \forall n\ge N,\quad a_{n+1}=a_n^2-a_n+1\\
&\qquad\Longleftrightarrow\qquad
\exists B\in\mathbb R\ \exists M\ \forall n\ge M,\quad W_{n+1}-W_n\le B.
\end{aligned}
$$

La cota es unilateral. No se restringe la magnitud de los descensos. Véase [`sylvester_iff_bounded_rises`](lean/Erdos243/Observable.lean).

### Por qué funciona

1. **Colas enteras.** Si la suma es $p/q$ con $q>0$, ponemos $D_n=qP_n$ y $C_n=D_n\sum_{j\ge n}1/a_j$. Al restar el prefijo se ve que $C_n$ es entero positivo. Se cumplen $D_{n+1}=a_nD_n$, $C_{n+1}=a_nC_n-D_n$ y $C_{n+1}/C_n\to1$. La última afirmación usa que la cola es asintótica a su primer sumando. [Prueba en Lean](lean/Erdos243/Tails.lean).
2. **De la cota a los saltos.** Tenemos $C_n=qW_n+C_{n+1}/a_n$. El segundo sumando acaba decreciendo, porque $C_{n+2}<2C_{n+1}$ y $a_{n+1}\ge 2a_n$ para $n$ grande. Así, una cota para los incrementos de $W$ da una cota entera $H\ge 1$ para los de $C$.
3. **Si falla la recurrencia.** Un salto nulo suficientemente tardío fuerza que todos los siguientes sean nulos, pues $C_{n+1}$ divide al salto siguiente y este es menor en valor absoluto que $C_{n+1}$. Dos saltos nulos consecutivos dan la recurrencia. Por tanto, si esta falla, los saltos acaban siendo enteros no nulos y de tamaño $o(C_n)$, de donde $C_n\to\infty$. [Prueba en Lean](lean/Erdos243/State.lean).
4. **Un bloque que impide avanzar.** Cada divisor común de $C_n,D_n$ persiste y divide alguna subida posterior, luego es $\le H$. Alcanzado el mayor divisor común posible $G$, los $a_i$ posteriores son coprimos dos a dos. Si $d$ dividiera a dos de ellos, entonces $dG$ dividiría a ambos estados tras el segundo. Elegimos $H$ de estos $a_i$ mayores que $H$. Cuando ya dividen a $D_m$, el teorema chino del resto produce por encima de $C_m$ un bloque de $H$ enteros consecutivos, cada uno múltiplo de uno de los elegidos. Ningún $C_n$ posterior puede ocuparlos, pues tendría un divisor común con $D_n$ mayor que $H$. Para cruzar el bloque hace falta subir al menos $H+1$, contradicción. [Prueba en Lean](lean/Erdos243/Crossings.lean).
5. **Recíproco.** Con la recurrencia, $a_{n+1}-1=a_n(a_n-1)$. Por tanto $P_n/(a_n-1)$ es constante en una cola, lo que acota $W_n$ y sus incrementos superiores.

### El paso que falta

La hipótesis del límite da $W_{n+1}/W_n=a_n^2/a_{n+1}\to1$. Esto controla el **cambio relativo**. Se necesita controlar el **incremento absoluto hacia arriba**. Por ejemplo, la sucesión auxiliar $w_n=(n+1)^2$ ilustra por qué el límite del cociente, por sí solo, no basta. Ese ejemplo no es un contraejemplo a Erdős, pues falta la estructura aritmética. La [proposición original](lean/Erdos243/Tails.lean) se declara como `Conjecture`. El [teorema de equivalencia](lean/Erdos243/Observable.lean) identifica exactamente la estimación pendiente.

## Otra equivalencia probada en Lean

Sea $x_n=\sum_{i\ge n}1/a_i$. La recurrencia también equivale a que existan enteros $b_n$, no nulos infinitas veces, tales que $P_n|b_n|\le K a_n^2$ desde cierto índice y $\sum b_nx_{n+1}$ sea racional. El punto decisivo es que un determinante divisible por $C_{n+1}$ termina siendo más pequeño que ese entero en valor absoluto. [Demostración paso a paso](companions.es.md) · [Código Lean](lean/Erdos243/Companion.lean).

## Una suma explícita

La [clasificación completa de las sumas con parte entera](floor.es.md) da una tercera equivalencia. La suma $\sum_n\lfloor a_n/2\rfloor x_{n+1}$ es racional si y solo si se cumple la recurrencia. La variante sin el factor $1/2$, es decir, $\sum_n a_n x_{n+1}$, siempre es irracional. [Teoremas en Lean](lean/Erdos243/FloorWeights.lean).

## Los récords de los numeradores reducidos

Si $p_n$ es el numerador de $x_n$ en forma irreducible y $R_n$ es su máximo hasta $n$, definimos

$$
 E_2(N)=\sum_{n<N}\min\bigl\{R_{n+1}-R_n,(p_{n+1}-p_n-2)_+\bigr\}.
$$

La recurrencia equivale a $E_2(N)=O(\sqrt{R_N})$. Solo cuentan las subidas que baten récord. Una caída de cualquier tamaño y su recuperación por debajo del récord anterior no aportan nada. [Prueba del criterio](records.es.md) · [Lean](lean/Erdos243/Two.lean) · [Restricciones para cuatro unidades](notes/erdos-243-cuatro.md).

## Varias sumas racionales

Fijado $r\ge1$, la recurrencia equivale a que existan $r$ columnas de pesos enteros independientes en cada cola, con sumas racionales y $|b_{nj}|/a_n\le f_j(W_n)$ finalmente para funciones no crecientes con $x\prod_j f_j(x)\to0$. La prueba permite huecos arbitrarios entre filas independientes. [Desigualdad de rango y aplicación](rank.es.md) · [Lean](lean/Erdos243/RankWeights.lean).

## Independencia sin hipótesis adicionales

Si $B_n=\lceil(a_n+1)/W_n^\gamma\rceil$ para $\gamma>0$ racional y los $c_n$ son enteros acotados, $\sum c_n B_n x_{n+1}$ es racional si y solo si $c_n=0$ finalmente. Se deduce independencia lineal para todas las partes de cualquier partición en conjuntos infinitos, junto con $1$. [Prueba del teorema](ceiling.es.md) · [Lean](lean/Erdos243/Partitions.lean) · [Extensión algebraica en papel](notes/erdos-243-techos.md).

## Inversiones de las colas

Una [nota en revisión](notes/erdos-243-grados.md) estudia el régimen $a_n^2/a_{n+1}=1+\lambda/n+o(1/n)$, con $\lambda\ge1$. Si la suma fuera racional, en ciertos intervalos casi todas las columnas inversas requerirían un grado algebraico creciente para tener una solución real. Queda por determinar si la existencia de las soluciones modulares en una misma órbita infinita excluye esos grados bajo la tasa indicada. [Lean](lean/Erdos243/Inverse.lean) comprueba la solución modular y una cota para tramos afines. La parte de geometría algebraica se desarrolla en papel.

## Qué permiten las congruencias en un tramo finito

Una [construcción en papel](notes/erdos-243-patrones.md) realiza cualquier lista finita de saltos enteros no nulos, multiplicados todos por el mismo cuadrado, entre numeradores reducidos primos. Permite fijar la suma racional positiva y retrasar el bloque tanto como se quiera. Las sucesiones construidas acaban cumpliendo la recurrencia. [Lean](lean/Erdos243/Realization.lean) demuestra el criterio de realización para alturas repetidas y distingue el caso en que se fija un solo denominador inicial para todas las longitudes.

Las columnas de un tramo pueden alcanzar el [grado algebraico máximo](lean/Erdos243/Degree.lean). Incluso una [columna con soluciones para todo módulo](notes/erdos-243-local.md) puede carecer de solución racional. [Lean comprueba el ejemplo](lean/Erdos243/LocalColumn.lean).

## ¿Cuándo coinciden dos sucesiones?

Según la [nota sobre separación](notes/erdos-243-separacion.md), si $a$ y $b$ satisfacen las hipótesis, una diferencia $|a_n-b_m|\le\exp(\theta\min(n,m))$ para índices suficientemente grandes y $0<\theta<(\log 2)/12800$ obliga a que las dos colas coincidan término a término. La nota incluye una versión con relaciones lineales y un criterio de reconstrucción del denominador anterior. [Lean verifica la parte aritmética final](lean/Erdos243/Separation.lean). La cota sobre ecuaciones hiperelípticas y el argumento asintótico se usan en papel.

## Cómo revisar el trabajo

| Material | Alcance |
| --- | --- |
| [Proyecto Lean y comandos](lean/README.md) | Hipótesis, construcción de las colas, congruencias y criterio |
| [Axiomas](checks/axioms.txt) · [Informe de verificadores](checks/lean-report.json) | Resultados de la revisión local de los teoremas seleccionados |
| [Índice de las notas](notes/README.md) | Borradores en español, pendientes de revisión independiente |
| [Cálculos en Python](checks/README.md) | Comprobaciones finitas de identidades y ejemplos |

## Antecedentes y alcance

La construcción de las colas se relaciona con [Koizumi, teorema 16](https://arxiv.org/abs/2504.05933). El argumento de los incrementos y los bloques prohibidos procede del trabajo de [Cook, §7](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf). Véanse también [Bado](https://www.researchgate.net/publication/413940355_Prime-Support_Rigidity_and_Primitive_Pseudo-Greedy_Dynamics_Partial_Progress_on_Erdos_Problem_243) y [las notas de DotCSV](https://github.com/dotcsv/ErdosProblems/tree/main/problems/243) para otros criterios y referencias. La formalización y los borradores fueron preparados por OpenAI Codex. No se reivindica prioridad sobre los resultados.

### Qué publicó DotCSV

El [índice de DotCSV](https://github.com/dotcsv/ErdosProblems/blob/main/problems/243/README.es.md) enlaza tres envíos a EPAD. En esta tabla $r_n=a_n^2/a_{n+1}$, y el dictamen corresponde a la revisión de cada envío del 18 de diciembre de 2026.

| Envío | Alcance del enunciado | Dictamen de EPAD |
| --- | --- | --- |
| [Tasas regulares](https://erdosproblemaday.com/submission/gjq7zh) | Si $r_n=1+\lambda/n+o(n^{-\lambda})$ con $\lambda>1$ fija, la suma es irracional. DotCSV reconoce un [antecedente del 14 de diciembre](https://github.com/techno-optimist/erdos-frontier-atlas/tree/main/experiments/codex-243-tails-20261214). | VERIFIED |
| [Perfiles cuadráticos](https://erdosproblemaday.com/submission/tfx7sg) | Tramos en que $C_n$ coincide con un polinomio cuadrático fijo y criterios adicionales sobre segundas diferencias. | PARTIAL |
| [Cota unilateral](https://erdosproblemaday.com/submission/vn8hxe) | Recurrencia bajo $r_n\le 1+1/n+c/(n\log n)$ finalmente, con $c<5/3$. | UNVERIFIED |

Estos dictámenes se refieren a los envíos enlazados. La [clasificación de pesos con techo](ceiling.es.md) y la [desigualdad de rango](rank.es.md) de este proyecto estudian sumas auxiliares. La comprobación de Lean es local. Ninguno de estos resultados decide por sí solo la conjetura general.

## Regenerar el resumen

Los dos PDF se generan con [el mismo archivo de Python](build_brief.py). Desde esta carpeta, en un entorno virtual con Python 3.12, ejecuta las dos líneas siguientes. Estas dependencias son opcionales para la lectura y las verificaciones.

~~~sh
python -m pip install -r requirements-pdf.txt
python build_brief.py
~~~
