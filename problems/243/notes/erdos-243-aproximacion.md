# Una prueba elemental para sucesiones definidas por redondeo

Esta nota da una condición necesaria de racionalidad en el [problema 243 de Erdős](https://erdosproblemaday.com/problem/243). No resuelve la conjetura completa. No se presupone una fórmula asintótica en potencias de $n$ o de $\log n$.

Sean $a_n$ enteros positivos estrictamente crecientes y $s_n=a_{n+1}/a_n^2\to1$.

## El término lineal es obligatorio

Supongamos que en un conjunto infinito de índices $I$ existen números algebraicos reales $\xi_n$ de grado acotado tales que

* el máximo $H_n$ de los valores absolutos de los coeficientes del polinomio mínimo primitivo entero de $\xi_n$ cumple $\log H_n=o(n)$,
* $|s_n-\xi_n|\le \exp(-\epsilon n)$ para un $\epsilon>0$ fijo.

Si $\sum 1/a_n$ es racional, para todo $n\in I$ suficientemente grande, $\xi_n$ es racional. Además, a lo largo de $I$,
$$
 a_{n+1}-\xi_n a_n^2=-a_n+1+o(1). \tag{1}
$$

**Demostración.** Denotemos por $q>0$ el denominador de la suma y usemos los estados enteros de [Koizumi](https://arxiv.org/abs/2504.05933),
$$
 D_n=q\prod_{i<n}a_i,\qquad C_n=D_n\sum_{j\ge n}\frac1{a_j}.
$$
La integridad se obtiene restando la suma parcial. Como $D_{n+1}=a_n D_n$ y $C_{n+1}=a_n C_n-D_n$, al eliminar $D_n$ se obtiene la identidad exacta
$$
 a_{n+1}=\frac{C_n}{C_{n+1}}a_n^2-a_n+\frac{C_{n+2}}{C_{n+1}}. \tag{2}
$$
Finalmente $a_{n+1}\ge a_n^2/2\ge 2a_n$. La cola a partir de $n+1$ es $O(a_n^{-2})$, luego $C_n\sim D_n/a_n$ y $C_{n+1}/C_n\to1$. Sumando los logaritmos de estos cocientes se obtiene $\log C_n=o(n)$.

Por (2), para $\lambda_n=C_n/C_{n+1}$ se tiene $|s_n-\lambda_n|=O(1/a_n)$. Por tanto $|\lambda_n-\xi_n|\le e^{-\epsilon' n}$ sobre $I$ desde cierto índice, con alguna constante $\epsilon'>0$. Si $P_n$ es el polinomio mínimo mencionado y $d_n$ su grado, ambas cantidades están en $[1/2,2]$ para $n$ grande, y en ese intervalo $|P'_n|\ll H_n$ por ser los grados acotados. Así
$$
 |P_n(\lambda_n)|\ll H_n e^{-\epsilon' n}.
$$
Si el valor no fuese cero, al limpiar denominadores tendríamos $|P_n(\lambda_n)|\ge C_{n+1}^{-d_n}=\exp(-o(n))$. Las desigualdades son incompatibles. Como el polinomio irreducible tiene la raíz racional $\lambda_n$, es de grado uno y $\xi_n=\lambda_n$. Sustituyendo en (2) se obtiene (1).

## Consecuencias

1. Si en infinitos índices $a_{n+1}=\xi_n a_n^2+o(a_n)$ con el grado y los coeficientes anteriores, la suma es irracional. En efecto, el crecimiento de $a_n$ da automáticamente la aproximación exponencial, y (1) contradice el error $o(a_n)$. Esto incluye redondear hacia arriba, hacia abajo o al entero más próximo en esos índices. Los otros pasos solo tienen que respetar las hipótesis originales.
2. Si todos los $\xi_n$ en $I$ son irracionales algebraicos de esa complejidad, basta la aproximación exponencial para excluir la racionalidad, incluso sin un error $o(a_n)$ en el paso entero.
3. En el caso racional, si $\xi_n=p_n/q_n$ en forma irreducible con $q_n>0$, para todo índice considerado suficientemente grande se tiene $q_n=C_{n+1}/\gcd(C_n,C_{n+1})$. En dos índices consecutivos de $I$, con numeradores positivos, $p_{n+1}\mid q_n$, pues $\gcd(C_n,C_{n+1})=\gcd(C_n,D_n)$ divide a $\gcd(C_{n+1},D_{n+1})$ por la recurrencia. Esto da otra obstrucción verificable a partir de aproximantes consecutivos.

Por ejemplo, desde un índice grande se puede tomar
$$
 a_{n+1}=\left\lfloor a_n^2\left(1+\frac{\sigma_n}{m_n}\right)\right\rfloor,
$$
donde $\sigma_n$ es cualquier sucesión de signos y $m_n\ge2$ son enteros con $m_n\to\infty$ y $\log m_n=o(n)$. Para un término inicial suficientemente grande la sucesión es creciente y cumple el límite. La suma es irracional con independencia del orden de los signos.

## Qué impide concluir el caso general

En la sucesión de Sylvester, $\xi_n=1$ cumple exactamente (1). Más aún, bajo racionalidad siempre existen aproximantes del tamaño admitido, precisamente $\lambda_n=C_n/C_{n+1}$. Para resolver el problema por esta vía habría que demostrar que la compatibilidad de (2) en todos los índices fuerza finalmente $\lambda_n=1$.

La compatibilidad tiene una formulación recíproca. Si hay racionales positivos $\lambda_n\to1$ tales que
$$
 a_{n+1}=\lambda_n a_n^2-a_n+\frac1{\lambda_{n+1}}
$$
desde algún índice, entonces la suma es racional. En efecto, para $n$ grande, $x_n=1/(a_n-1/\lambda_n)$ está bien definido, es racional y tiende a cero. La identidad da $x_n-1/a_n=1/(\lambda_n a_n^2-a_n)=x_{n+1}$. Esto demuestra la equivalencia, pero no la constancia final de los $\lambda_n$.
