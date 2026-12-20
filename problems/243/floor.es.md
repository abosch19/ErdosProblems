# ¿Cuándo es racional una suma con partes enteras?

[Problema 243](README.es.md) · [English](floor.md) · [Enunciado en Lean](lean/Erdos243/FloorWeights.lean)

**Clasificación verificada en Lean.** Se resuelve una pregunta auxiliar para todo parámetro real. El problema original sigue abierto.

Supongamos que los enteros positivos $a_n$ son estrictamente crecientes, que $a_{n+1}/a_n^2\to1$ y que $x_0\in\mathbb Q$, donde $x_n=\sum_{j\ge n}1/a_j$. Para $\alpha\in\mathbb R$ definimos

$$
F(\alpha)=\sum_{n\ge0}\lfloor\alpha a_n\rfloor x_{n+1}.
$$

## Teorema

La serie converge absolutamente. Se tiene $F(0)=0$. Para $\alpha\ne0$, **$F(\alpha)$ es racional si y solo si** se cumplen las tres condiciones siguientes.

1. Desde algún índice se tiene $a_{n+1}=a_n^2-a_n+1$.
2. El número $\alpha$ es racional y $0<\alpha<1$.
3. El denominador reducido de $\alpha$ divide a $a_n-1$ desde algún índice.

Por tanto $F(\alpha)$ es irracional para todo irracional $\alpha$, y también para $\alpha<0$ o $\alpha\ge1$. En particular $F(1)$ siempre es irracional.

Para $\alpha=1/2$ la tercera condición es automática bajo la primera porque $a_{n+1}-1=a_n(a_n-1)$ es par. Resulta la equivalencia

$$
\boxed{\quad F(1/2)\in\mathbb Q\quad\Longleftrightarrow\quad
a_{n+1}=a_n^2-a_n+1\ \text{finalmente}.\quad}
$$

[Lean conecta esta equivalencia con el enunciado de Formal Conjectures](lean/Erdos243.lean). La dificultad pendiente es demostrar que $F(1/2)$ es racional usando solo las hipótesis originales.

## Una prueba corta del caso de la parte entera

Sea $x_0=p/q$, con $q>0$. Escribimos $P_n=\prod_{j<n}a_j$, $D_n=qP_n$, $C_n=D_n x_n$. Los $C_n$ son enteros positivos y $C_{n+1}/C_n\to1$. Por tanto $\log C_n=o(n)$ y $\log a_n$ crece al menos geométricamente a partir de cierto índice. Obsérvese que $x_{n+1}\sim1/a_n^2$.

Si $F(\alpha)=u/v$ con $v>0$, para $b_n=\lfloor\alpha a_n\rfloor$ los números

$$
z_n=v D_n\sum_{i\ge n}b_i x_{i+1}
$$

son enteros, pues $z_0=qu$ y $z_{n+1}=a_nz_n-v b_n C_{n+1}$. Además, $b_i x_{i+1}=O(1/a_i)$, lo cual prueba la convergencia absoluta y da $z_n=O(C_n)$. Luego

$$
\frac{z_n}{v C_{n+1}}
=\frac{b_n}{a_n}+\frac{z_{n+1}}{v a_n C_{n+1}}
=\alpha+O(1/a_n).
$$

Dos de estas aproximaciones consecutivas, si son distintas, distan al menos $1/(v C_{n+1}C_{n+2})$. Ese mínimo supera finalmente la suma de los errores. Por ello las fracciones son constantes a partir de algún índice y su valor es $\alpha\in\mathbb Q$.

Al sustituir en la ecuación de los $z_n$ obtenemos

$$
b_n=\alpha\left(a_n-\frac{C_{n+2}}{C_{n+1}}\right).
$$

La diferencia $\alpha(a_n-1)-b_n$ tiende a cero y es un múltiplo entero del inverso del denominador de $\alpha$. Acaba siendo cero. Si $\alpha\ne0$, esto fuerza $C_{n+2}=C_{n+1}$ desde algún índice y, por tanto, la recurrencia. La identidad $\lfloor\alpha a_n\rfloor=\alpha(a_n-1)$ da $0\le\alpha<1$ y la condición de divisibilidad.

Recíprocamente, con esas tres condiciones se tiene $\lfloor\alpha a_n\rfloor=\alpha(a_n-1)$ y $x_{n+1}=1/(a_{n+1}-1)$ para $n$ grande. Así, cada sumando posterior vale $\alpha/a_n$. El prefijo es racional y la cola también.

## El resultado más general que verifica Lean

Se permiten pesos enteros $b_n$ arbitrarios, no nulos infinitas veces. Escribamos $W_n=P_n/a_n$ y $\beta_n=b_n/a_n$. La condición es

$$
W_n^2\,|\beta_{n+1}-\beta_n|\le K \quad\text{desde algún índice}. \tag{1}
$$

Entonces la serie $\sum b_n x_{n+1}$ converge absolutamente y su racionalidad implica la recurrencia de Sylvester. Si además $\beta_n\to\alpha$, la racionalidad equivale a la recurrencia junto con la condición $b_n=\alpha(a_n-1)$ desde algún índice. En particular, esto vale siempre que $|b_n-\alpha a_n|=O(2^n)$.

En el caso límite (1), la separación de fracciones de la prueba corta solo da una cota para un determinante. El paso adicional es el siguiente.

1. **Estimación.** En una cola, $1\ll W_n\asymp C_n$, $W_{n+1}\le2W_n$ y $a_{n+1}\ge8a_n$. Así $W_n^2 2^n/a_n$ queda acotado y de (1) se deduce $|\beta_n|\ll2^n$. La comparación geométrica da $|z_n|\ll 2^n C_n$. Igual que antes, $z_n/(v C_{n+1})=\beta_n+O(2^n/a_n)$. Por tanto $L_n=z_nC_{n+2}-z_{n+1}C_{n+1}$ está acotado. [Estimaciones en Lean](lean/Erdos243/Slopes.lean) · [Transferencia](lean/Erdos243/SlowVariation.lean).
2. **Tres puntos enteros.** Con $h_n=C_{n+1}-C_n$, el entero $C_{n+1}$ divide a $L_{n-1}h_{n+1}-L_n h_n$ por expansión directa. Como los $L_n$ están acotados y $h_n=o(C_n)$, el determinante se anula desde algún índice. Si la recurrencia falla, finalmente $h_n\ne0$, de modo que $L_{n-1}/h_n$ es constante. Una constante no nula acotaría los saltos, lo que fuerza la recurrencia por el [criterio de incrementos](README.es.md). Luego $L_n=0$ finalmente. [Prueba en Lean](lean/Erdos243/Brackets.lean).
3. **Proporción fija.** Entonces $z_n/(vC_{n+1})$ acaba siendo constante. La constante es racional y no puede ser cero, pues los pesos tienen soporte infinito. El argumento de la prueba corta fuerza la recurrencia, contradicción. Si $\beta_n$ tiene límite, una vez establecida la recurrencia $C_n$ es constante en una cola y los enteros $z_n$ convergen. De ahí se obtiene la fórmula exacta para $b_n$. [Clasificación formal](lean/Erdos243/Rigidity.lean).

El trabajo usa la construcción de colas de [Koizumi](https://arxiv.org/abs/2504.05933) y el criterio de incrementos de [Cook, §7](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf). La verificación en Lean cubre los enunciados indicados. La prueba corta se incluye como explicación independiente.
