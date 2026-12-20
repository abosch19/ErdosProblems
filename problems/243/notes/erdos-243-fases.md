# Reciprocidad cuadrática en los tramos con saltos de subida a lo sumo tres

Continuación de [Persistencia de primos](erdos-243-primos.md). Es una exclusión parcial para el [problema 243](https://erdosproblemaday.com/problem/243), sin hipótesis de velocidad. Las fracciones se toman reducidas y puede haber cancelaciones. Esta nota no tiene revisión independiente.

## 1. Resultado

Bajo las hipótesis de la pregunta de Erdős, sean
$$
 \sum_{j\ge i}\frac1{a_j}=\frac{p_i}{v_i},\quad
 \gcd(p_i,v_i)=1,\quad q_i=a_i p_i-v_i,\quad
 t_i=q_i-p_i,\quad J_i=p_{i+1}-p_i,\quad
 R_N=\max_{i\le N}p_i .
$$
Contamos un índice $i$ como excepcional si ocurre al menos una de las situaciones siguientes.

- $t_i<0$ y $t_i\equiv7$ o $9\pmod{24}$.
- $t_i<0$ y $t_{i+1}<0$.

Sea $B_N$ el número de esos índices con $i<N$. Si no hay recurrencia final de Sylvester, necesariamente
$$
 \limsup_{N\to\infty}
 \frac{B_N+\sum_{i<N}(J_i-3)_+}{\sqrt{R_N}}=\infty .
 \tag{1}
$$
En particular, si $J_i\le3$ finalmente, cualquiera de estas hipótesis adicionales obliga a la recurrencia.

1. $t_i\ge-2$ finalmente, incluso si hay términos negativos consecutivos.
2. Los $t_i$ negativos están aislados y son $\ge-14$ finalmente.
3. Los $t_i$ negativos están aislados y ninguno es $7$ o $9$ módulo 24, desde cierto índice.

La primera afirmación se justificará aparte, pues no se deduce directamente del recuento en (1). El parámetro $J_i$ puede tener descensos grandes por reducción incluso en el primer caso.

## 2. Intervalo y congruencia reforzada

Usamos los [§§1 a 3 de la nota anterior](erdos-243-primos.md). En ausencia de recurrencia se tienen $p_i\to\infty$, $t_i=o(p_i)$ y $t_i\ne0$ finalmente. Hay primos $P>17$ arbitrariamente grandes y alturas $X\to\infty$ con $\sqrt X/P\to\infty$, tales que, hasta el primer cruce $N$ de $X$, $R_N\sim X$ y hay un segmento de ascenso neto $\ge X/10$ donde
$$
 p_{i+1}=p_i+t_i=a_i p_i-v_i,\quad v_{i+1}=a_i v_i,\quad
 P\nmid p_i.
$$
La presencia de 2 y de 3 en $v_i$ es constante en el segmento, incluidos sus extremos. Esta reducción usa una potencia de primo extraída de un denominador nuevo y el último ascenso de $3X/5$ a $X$. En él no cabe una cancelación, porque reducir por un factor $\ge2$ devolvería la altura por debajo de $3X/5$.

Cortamos en los pasos $J_i>3$ y en los pasos excepcionales. En cada bloque restante todas las subidas son de tamaño a lo sumo 3. Si $v_i$ es par o si ni 2 ni 3 dividen a $v_i$, el [§5 anterior](erdos-243-primos.md) ya acota el ascenso neto por $100P$ sin usar ninguna otra hipótesis sobre los descensos.

Queda el caso $v_i$ impar divisible por 3. Los $p_i$ no son múltiplos de 3, los $a_i$ son impares y los $t_i=(a_i-1)p_i-v_i$ son impares. Sus únicos valores positivos posibles son 1 y 3. Además, para dos pasos consecutivos del bloque se cumple
$$
 t_i=a_{i-1}^2 t_{i-1}-
 (a_{i-1}^2-a_{i-1}+1-a_i)p_i
 \equiv a_{i-1}^2 t_{i-1}\pmod{2p_i}.
 \tag{2}
$$
La igualdad se obtiene de las dos recursiones y la congruencia del hecho de que el paréntesis es par. Tanto $t_{i-1}$ como $t_i$ son coprimos con $p_i$ por la coprimalidad de alturas consecutivas. Por ello $t_{i-1}t_i$ es cuadrado módulo $2p_i$. En particular, si $p_i$ es par, ambos saltos son iguales módulo 4 y, si $4\mid p_i$, lo son módulo 8.

## 3. Una regla local de signos

Para $r$ impar no nulo escribimos $L_r(p)=(p/|r|)$, símbolo de Jacobi, con valor 1 si $|r|=1$. Consideremos saltos consecutivos $r,u$ con altura intermedia $p$. Por (2) se cumple
$$
 L_r(p)L_u(p)=
 \begin{cases}
 (-1)^{((p-1)/2)((u-r)/2)},& p\text{ impar},\\[2mm]
 (-1)^{(p/2)((u-r)/4)},& p\text{ par}.
 \end{cases}
 \tag{3}
$$
En el primer caso se usa la reciprocidad cuadrática sobre $(ru/p)=1$. Para los signos negativos se usa $(-1/p)=(-1)^{(p-1)/2}$, por lo que la fórmula con $r,u$ con signo sigue siendo la misma. En el segundo, poniendo $p=2^e p'$ con $p'$ impar, $r\equiv u\bmod4$ da $L_r(p')L_u(p')=1$. Si $e=1$ queda el factor $(2/|r|)(2/|u|)=(-1)^{(u-r)/4}$, y si $e\ge2$ el factor es 1, usando $r\equiv u\bmod8$. También se tiene siempre
$$
 L_u(p+u)=L_u(p)
 \tag{4}
$$
cuando los argumentos son coprimos con $u$.

## 4. El cambio entre clases de alturas

Entre dos apariciones consecutivas del salto 3, la altura de partida no puede pasar de ser 1 módulo 3 a ser 2 módulo 3 dentro del bloque. Supongamos lo contrario. La lista intermedia no contiene saltos 3 y alterna unos y negativos, pues no hay dos negativos consecutivos y dos unos seguidos obligarían a pisar un múltiplo de 3.

**Sin unos.** El único paso intermedio es un negativo $u\equiv1\bmod3$. Las alturas a sus lados son $p$ y $p+u$, de paridades opuestas. La intersección con el salto 3 en la altura par exige $u\equiv3\bmod4$. En la altura impar el signo de (3) es 1. Pero el producto de ambos signos debe ser $L_3(p)L_3(p+u)=-1$ por (4), pues se cambia de clase módulo 3. El signo par ha de ser negativo, lo cual exige $u\equiv7\bmod8$. Así $u\equiv7\bmod24$, excluido.

**Con unos.** Todos los unos parten de alturas de la clase 1 módulo 3. Sus alturas de partida tienen la misma paridad, porque dos unos sucesivos de la lista están separados por exactamente un negativo.

Si los unos parten de alturas impares, consideramos el último. Termina en una altura par $p\equiv2\bmod3$. El siguiente salto no puede ser 3 por (2). Debe ser un negativo $u$, y el salto posterior es 3. Así $3\mid u$, $u\equiv1\bmod4$ y $p+u\equiv2\bmod3$. Para la terna $1,u,3$ el producto de los signos de (3) es $-1$ por (4). Su exponente de $-1$ vale módulo 2
$$
 \frac p2\frac{u-1}4+\frac{p+u-1}2\frac{3-u}2
 \equiv \frac p2\left(\frac{u-1}4+1\right).
$$
Debe ser impar, así que $u\equiv1\bmod8$. Junto con $3\mid u$ esto da $u\equiv9\bmod24$, también excluido.

Si los unos parten de alturas pares, consideramos el primero, con altura de partida $q$. Debe estar precedido por un negativo $u$, y antes de este viene un 3. Tenemos $3\mid u$, $u\equiv1\bmod4$ y $p=q-u\equiv1\bmod3$. Para la terna $3,u,1$ el producto de signos es $+1$. Su exponente vale módulo 2
$$
 \frac{q-u-1}2\frac{u-3}2 + \frac q2\frac{1-u}4
 \equiv \frac q2-1+\frac q2\frac{u-1}4 .
$$
Debe ser par, lo que vuelve a dar $u\equiv1\bmod8$ y la misma contradicción.

## 5. Conclusión

Las alturas de partida de los saltos 3 están separadas en a lo sumo dos grupos consecutivos de clase fija módulo 3. Entre dos apariciones consecutivas de 3, los pasos intermedios tienen suma a lo sumo 1, pues alternan unos y negativos. Si las dos alturas de partida están en el mismo grupo, la suma intermedia es múltiplo de 3 y por tanto $\le0$. Las alturas de partida en el grupo solo pueden subir a lo sumo 3 de una vez. No pueden saltarse sin pisarlo un múltiplo de $P$ de la clase correspondiente. Estos múltiplos aparecen cada $3P$. De aquí una subida neta de a lo sumo $3P$ por grupo. En el cambio de grupo la subida es a lo sumo 4, y los segmentos inicial y final sin saltos 3 aportan a lo sumo 1 cada uno. Incluido el último 3, basta $100P$ para todo el bloque.

Si $S'=B_N+\sum_{i<N}(J_i-3)_+$, hay a lo sumo $S'$ cortes. Las contribuciones positivas de los cortes suman a lo sumo $4S'$ y por tanto
$$
 X/10\le100P(S'+1)+4S'.
$$
Como $\sqrt X/P\to\infty$ se obtiene (1).

Si solo se permite $t_i\ge-2$ finalmente y $J_i\le3$, en el caso pendiente los saltos son $-1,1,3$. Un 1 interior tiene vecinos que no son 1. Entre sus dos alturas, una es par, de modo que (2) exige que uno de los vecinos sea 1 módulo 4. Ninguno de $-1,3$ lo es. Quitados los pasos extremos ya no hay 1. Los saltos restantes son 3, que no cambia la clase módulo 3, y $-1$, que solo cambia de 2 a 1. Por tanto hay a lo sumo un $-1$ y vuelve a regir la cota $100P$. Esto concluye el primer caso. $\square$

Quedan posibles los bloques con descensos consecutivos, así como los descensos aislados en las dos clases indicadas. Tampoco se sabe deducir una cota fija para los saltos de subida a partir del problema general.
