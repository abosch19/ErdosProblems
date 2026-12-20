# Cuándo puede ser algebraica una suma de funciones racionales de los términos

Nota de investigación sin revisión independiente sobre [Erdős 243](https://erdosproblemaday.com/problem/243). Se formula un criterio general de telescopado exacto. Se usan las dos hipótesis de la pregunta y ninguna hipótesis adicional sobre la velocidad con la que el cociente tiende a 1.

## 1. Resultado

Sean $a_n$ enteros positivos estrictamente crecientes con $a_{n+1}/a_n^2\to1$ y $S=\sum1/a_n\in\mathbb Q$. Escribimos
$$
 x_n=\sum_{j\ge n}1/a_j,\qquad d_n=a_n-1/x_n,\qquad H_n=\log a_n,
 \qquad f_n(T)=T^2/d_n-T+d_{n+1}.
$$
Se tiene $a_{n+1}=f_n(a_n)$, $d_n\to1$ y $h(d_n)=o(n)$, como en la [nota sobre independencia, §2](erdos-243-independencia.md).

Usamos para una función racional la altura logarítmica del vector conjunto de coeficientes del numerador y denominador reducidos, escalados a enteros sin factor común. Su grado es el máximo de los grados de ambos polinomios. Para la función cero ponemos grado y altura iguales a cero.

**Teorema.** Sean $R_n\in\mathbb Q(T)$, de grado a lo sumo un entero fijo $m\ge1$, con $R_n(\infty)=0$ y $h(R_n)=o(H_n)$. Se omite, si hace falta, un prefijo donde haya polos en los valores elegidos. Las condiciones siguientes son equivalentes.

1. $\alpha=\sum_n R_n(a_n)$ es algebraico.
2. $\alpha$ es racional.
3. Hay funciones $g_n\in\mathbb Q(T)$ para todo índice suficientemente grande, de grado a lo sumo $m$, con $g_n(\infty)=0$ y $h(g_n)=o(H_n)$ que satisfacen como **identidades de funciones racionales**
$$
 R_n(T)=g_n(T)-g_{n+1}(f_n(T)). \tag{1}
$$

Si no se cumple ninguna y $\alpha$ no es un número de Liouville, para cada entero $l\ge1$ existe $M_l<\infty$ con
$$
 |P(\alpha)|\ge(2+\|P\|_\infty)^{-M_l}\qquad
 (0\ne P\in\mathbb Z[X],\ \deg P\le l). \tag{2}
$$

El resultado implica, por ejemplo, que cualquier serie de esta clase que sea algebraica se reconoce formalmente por diferencias racionales de grado acotado, incluso si los coeficientes cambian de manera irregular en cada paso.

## 2. Cotas y desarrollo formal

Se tiene $H_n\sim c2^n$ con $c>0$ y $\sum_{i<n}H_i=(1+o(1))H_n$. La cota de altura y la condición en infinito dan
$$
 |R_n(a_n)|\le e^{(-1+o(1))H_n},\qquad
 h(R_n(a_n))\le (m+o(1))H_n .
$$
En efecto, al evaluar el denominador de coeficiente principal entero no nulo, su primer término domina la suma de los demás. Esto también excluye polos tardíos. El numerador tiene grado estrictamente inferior. Las cotas prueban convergencia absoluta y para $B_n=\sum_{i<n}R_i(a_i)$ dan $h(B_n)\le(m+o(1))H_n$, sumando los logaritmos de los denominadores y usando que los prefijos están acotados.

Empezamos con una subsucesión infinita arbitraria. Se aplica la construcción de cuerpos del [§4 de la nota sobre subseries](erdos-243-subseries.md) con $z_n=1/a_n$. En el cuerpo $K$ incluimos las clases de los $d_{n+j}$ y los coeficientes de los $R_{n+j}$ para todo $j\ge0$ fijo, y en el cuerpo mayor también los prefijos y los $z_n$. Para los coeficientes de las funciones se usa la representación entera primitiva con primer coeficiente no nulo del denominador positivo. La selección diagonal permite fijar para cada desplazamiento los grados y los coeficientes que se anulan. Todos los elementos de $K$ tienen representantes de altura $o(H_n)$.

Con $Z=1/T$, desarrollamos en infinito
$$
 F_n(T)=\sum_{j\ge0}R_{n+j}(f_{n+j-1}\circ\cdots\circ f_n(T)). \tag{3}
$$
La composición vacía es la identidad. El término $j$ tiene orden en $Z$ al menos $2^j$. La serie formal de clases se denota por $\mathcal F_0(T)\in K[[T^{-1}]]$. Los coeficientes de grado fijo tienen altura $o(H_n)$. Antes del grado $L$ fijo, la evaluación truncada en $T=a_n$ aproxima $\alpha-B_n$ con error $\le e^{(-L+o(1))H_n}$.

Precisemos esta última afirmación cuando los coeficientes varían. Los sumandos con $2^j<L$ son una cantidad fija de funciones de grado acotado con coeficientes de altura $o(H_n)$. Al escribir cada una en la variable $Z$, se puede normalizar el denominador para que tenga término constante 1. Tras restar la truncación, el numerador es divisible por $Z^L$, todos los coeficientes tienen altura $o(H_n)$ y el denominador evaluado es $1+o(1)$. El resto de (3) se acota usando la convergencia anterior y $H_{n+j}=(1+o(1))2^jH_n$ uniforme en $j\ge0$.

## 3. Una serie formal algebraica ha de ser racional

Denotemos por $\mathcal F_k$ la serie de clases con inicio en $n+k$, con su propia variable, y por $R^{(k)},f^{(k)}$ las clases de las funciones respectivas. Se cumple
$$
 \mathcal F_k(T)=R^{(k)}(T)+\mathcal F_{k+1}(f^{(k)}(T)).
$$
Si $\mathcal F_0$ es algebraica sobre $K(T)$, lo mismo ocurre en cada paso y el grado mínimo en la variable de la serie permanece constante. En efecto, una relación en el paso siguiente da otra del mismo grado en el actual por sustitución. A la inversa, al sustituir la igualdad en una relación mónica mínima del paso actual y separar sus coeficientes en la base $1,T$ sobre $K(f^{(k)})$ se obtienen relaciones para el siguiente. Los elementos de la base siguen siendo independientes sobre las series de Laurent en $1/f^{(k)}$ por paridad de órdenes en infinito. La primera componente es mónica de igual grado y la otra tiene grado menor, luego esta última es cero.

Sea $e$ el grado mínimo y $g^{(k)}$ el opuesto del coeficiente de grado $e-1$ del polinomio mónico mínimo, dividido por $e$. Por unicidad de la relación mónica mínima las sustituciones dan
$$
 g^{(k)}(T)=R^{(k)}(T)+g^{(k+1)}(f^{(k)}(T)).
$$
Por ello $\mathcal F_0-g^{(0)}$ es la composición de una serie de Laurent con un polinomio de grado $2^j$ para todo $j\ge0$. Si no es cero, su orden tiene que ser divisible por $2^j$ para todo $j$ y por tanto es cero. En tal caso, restando el término constante común se repite el argumento con una serie de orden positivo. Se concluye que la diferencia es constante. Así $\mathcal F_0$ es racional y se anula en infinito.

## 4. Prueba de la equivalencia

La condición (1) implica racionalidad por telescopado, ya que $g_n(a_n)\to0$. La racionalidad implica algebraicidad. Supongamos ahora que $P(\alpha)=0$ para un polinomio entero no nulo.

En cada diagonal del §2, si $\mathcal F_0$ fuera trascendente sobre $K(T)$, el [lema 2 de la nota sobre subseries](erdos-243-subseries.md) aplicado a $P(Y+W)$ en dimensión uno daría que $P(B_n+W)$ es finalmente idénticamente cero. El argumento de ese lema usa únicamente la independencia formal, las cotas de altura y el error de truncamiento, establecidos aquí con $z_n=1/a_n$. El coeficiente principal de $P$ impide esa conclusión. Así $\mathcal F_0$ es algebraica y por el §3 es una función racional $g\in K(T)$.

Elijamos representantes $g_{0,n}\in\mathbb Q(T)$ de sus coeficientes en la diagonal, con $g_{0,n}(\infty)=0$, grado fijo y altura $o(H_n)$. Entonces para cada $L>0$ fijo
$$
 \big|\alpha-B_n-g_{0,n}(a_n)\big|\le e^{(-L+o(1))H_n}.
 \tag{4}
$$
Basta comparar los truncamientos de (3) y de $g$, que coinciden hasta cualquier grado fijo a partir de cierto índice de la diagonal. El racional $r_n=B_n+g_{0,n}(a_n)$ tiene altura $O(H_n)$. La desigualdad (4) obliga a $P(r_n)=0$ finalmente porque un valor racional no nulo de esa altura no puede ser tan pequeño. Como $r_n\to\alpha$ y hay solo un número finito de raíces de $P$, finalmente $r_n=\alpha$. En particular $\alpha\in\mathbb Q$.

Además $\deg g\le m$. En efecto, si el grado fijo es $b$, entonces
$$
 h(g_{0,n}(a_n))=b H_n+o(H_n).
$$
Para $g=0$ es inmediato. En otro caso se toma una fracción coprima sobre $K$ y se conserva la no anulación del resultante en la diagonal. El máximo absoluto de los dos polinomios enteros evaluados es $\exp((b+o(1))H_n)$ por el término dominante. El máximo común divisor divide el resultante entero no nulo, de logaritmo $o(H_n)$, por la identidad de Bézout del resultante. Si uno de los polinomios es constante se obtiene la misma cota directamente. Por otra parte $h(\alpha-B_n)\le(m+o(1))H_n$. Esto da el grado pedido.

Para pasar de la diagonal a todos los índices, en cada $n$ tomamos entre las funciones racionales de grado $\le m$ que se anulan en infinito y tienen valor $\alpha-B_n$ en $a_n$ una de altura mínima. Hay candidatas, por ejemplo $a_n(\alpha-B_n)/T$, y el mínimo existe por finitud a altura y grado acotados. Llamamos $g_n$ a la elegida. Si $h(g_n)/H_n$ no tendiese a cero, habría una subsucesión con ese cociente separado de cero. Empezando el §2 en ella hemos construido candidatas de altura $o(H_n)$ en una subsucesión, contradicción.

Por último,
$$
 g_n(a_n)-R_n(a_n)-g_{n+1}(f_n(a_n))=0 .
$$
El numerador de la expresión con variable $T$ tiene grado acotado y coeficientes de altura $o(H_n)$ tras quitar denominadores. Si no fuera idénticamente cero no podría tener la raíz $a_n$ por el teorema de la raíz racional. Esto prueba (1) en todos los índices suficientemente grandes. $\square$

## 5. Aproximaciones por polinomios

Si $\alpha$ es irracional y falla (2) para algún $l$, se pueden elegir polinomios no nulos $P_n$ de grado acotado en una subsucesión infinita con $\log(2+\|P_n\|_\infty)=o(H_n)$ y $|P_n(\alpha)|\le e^{-L H_n}$ para todo $L$ fijo finalmente. Se toma $H_n$ comparable con la media geométrica del logaritmo de la altura y $-\log |P_n(\alpha)|$, como en el [§6 de la nota sobre subseries](erdos-243-subseries.md).

Añadimos los coeficientes de $P_n$ a $K$. De nuevo el lema de transferencia y el §3 fuerzan una función racional $g$ en la diagonal y la aproximación (4). Como $\alpha$ es irracional, todas las aproximaciones racionales de (4) son distintas de $\alpha$. Sus alturas son $O(H_n)$ y el error es menor que cualquier potencia del inverso del denominador. Esto implica que $\alpha$ es de Liouville, lo que prueba la afirmación. $\square$

## 6. Series con dos términos consecutivos

Sean $u_n,v_n$ racionales de alturas $o(H_n)$. Entonces
$$
 L=\sum_n\frac{u_n a_n+v_n}{a_{n+1}}
$$
es algebraico **si y solo si** $u_n=0$ finalmente y $v_n$ es finalmente constante. En ese caso es racional. Si $u_n$ es finalmente no nulo, la suma es trascendente con la cota (2). En particular, esto vale siempre para $\sum a_n/a_{n+1}$ y para $\sum (a_n-1)/a_{n+1}$, incluso en las sucesiones de Sylvester.

Para demostrarlo se toma $R_n(T)=(u_n T+v_n)/f_n(T)$ de grado a lo sumo dos. Si existiera el telescopado (1), para cada $n$ tardío con $u_n\ne0$ se tendría
$$
 g_n(T)-g_n(d_n-T)=\frac{u_n(2T-d_n)}{f_n(T)}. \tag{5}
$$
Se usa que $f_n(d_n-T)=f_n(T)$. Las dos raíces de $f_n$ son distintas finalmente porque $d_n,d_{n+1}\to1$, ninguna es cero y la involución las intercambia. El lado derecho tiene polos en ambas raíces, de modo que $g_n$ tiene un polo en al menos una, digamos $\xi$. Además $\xi\ne d_n$ porque $f_n(d_n)=d_{n+1}\ne0$.

En el paso $n-1$, las preimágenes de $\xi$ por $f_{n-1}$ aportan por lo menos dos polos con multiplicidad a $g_{n-1}$, pues $R_{n-1}$ solo tiene posibles polos en preimágenes de cero y $\xi\ne0$. Ninguna de esas preimágenes es cero porque $f_{n-1}(0)=d_n\ne\xi$. Así, en el paso $n-2$ las preimágenes de estos polos aportan al menos cuatro polos con multiplicidad a $g_{n-2}$, sin posibilidad de cancelación. Esto contradice la cota de grado dos. Por tanto $u_n$ debe ser finalmente cero. Para $v_n$ se aplica el [teorema 2 de la nota sobre subseries](erdos-243-subseries.md) con los índices desplazados.

Para la cota (2) cuando $u_n$ es finalmente no nulo, si fallara se llegaría en el §5 a una serie formal racional en la diagonal. En la notación del §3, $\deg g^{(k+1)}\le(\deg g^{(k)}+2)/2$, luego esos grados son finalmente a lo sumo dos. La misma contradicción por (5) funciona sobre el cierre algebraico de $K$, pues los $u^{(k)}$ de la diagonal no son nulos. Esto prueba la cota.

## 7. Una equivalencia específica para la conjetura

Consideremos la serie convergente
$$
 M=\sum_{n\ge1}(a_n-1)\sum_{i>n}\frac1{a_i}.
$$
Usando $a_n x_{n+1}=d_n x_n$ se obtiene
$$
 M=d_1 x_1+\sum_{n\ge2}(d_n-1)x_n.
$$
Por los [lemas de la nota sobre subseries](erdos-243-subseries.md), $M$ es racional si se cumple finalmente la recurrencia y en cualquier contraejemplo sería trascendente con la cota (2). En efecto, en un contraejemplo $d_n-1$ nunca se anula a partir de cierto índice y tiene altura $o(H_n)$. Se trata de una condición equivalente adicional, sin que aquí se haya establecido la racionalidad de $M$ en general.
