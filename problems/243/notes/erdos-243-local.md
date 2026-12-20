# Una columna con soluciones para todo módulo y ninguna solución racional

[Problema 243](../README.es.md) · [Grados algebraicos](erdos-243-grados.md) · [Realización de patrones](erdos-243-patrones.md) · [Lean](../lean/Erdos243/LocalColumn.lean) · [Python](../checks/verificar-243-local.py)

**Alcance.** Lean verifica el ejemplo de los apartados 1 y 2 para todo módulo positivo. En el apartado 3 se comprueba en papel que la columna aparece, con escala fija, dentro de órbitas enteras que cumplen todas las hipótesis de Erdős. La recurrencia de Sylvester se cumple a partir del quinto término.

## 1. Los cuatro saltos

Para la lista $(4900,75,625,9)$, las incógnitas de la última columna de [inversión](erdos-243-grados.md), leídas de derecha a izquierda a partir del valor diagonal $9$, satisfacen
$$
 x^2=5625,\qquad y(y+625)=700x,\qquad z(z+700)=5600y.
 \tag{1}
$$
Sobre los complejos, $x=\pm75$. Resolviendo las otras dos ecuaciones se obtiene la tabla completa.

| $x$ | $y$ | $z$ |
| --- | --- | --- |
| $75$ | $75$ | $-350\pm50\sqrt{217}$ |
| $75$ | $-700$ | $-350\pm350\sqrt{-31}$ |
| $-75$ | $-100$ | $-350\pm250\sqrt{-7}$ |
| $-75$ | $-525$ | $-350\pm350\sqrt{-23}$ |

Solo la primera fila da soluciones reales. Puesto que $14^2<217<15^2$, ninguna es racional.

## 2. Soluciones simultáneas de las tres ecuaciones módulo cualquier entero positivo

Para un primo impar $p$ distinto de $7$ y $31$, al menos uno de $-31,-7,217$ es un cuadrado no nulo módulo $p$. En efecto, el producto de los dos primeros es el tercero y el producto de dos no cuadrados en $\mathbb F_p^\times$ es cuadrado. Para $p=7$ sirve $-31\equiv2^2$. Para $p=31$ sirve $-23\equiv15^2$.

Estas raíces se elevan a cualquier potencia del primo porque la derivada $2t$ es una unidad en la raíz. Para dos usamos $217\equiv1\bmod8$. Si $t$ impar es raíz módulo $2^b$ para $b\ge3$, los cuadrados de $t$ y $t+2^{b-1}$ difieren en $2^b$ módulo $2^{b+1}$. Una de las dos elecciones funciona al nivel siguiente.

En cada potencia prima se sustituye la raíz en la fila correspondiente, sin efectuar divisiones. Las tres coordenadas se combinan con el teorema chino del resto. Las filas pueden ser diferentes en los distintos factores del módulo. Así se demuestra [`modular_without_rational`](../lean/Erdos243/LocalColumn.lean). La conclusión solo se refiere a la última columna. No se afirma que todas las anteriores admitan soluciones para todo módulo.

## 3. Una familia con esos saltos multiplicados por 32

Pongamos
$$
 K=4\cdot4975\cdot125\cdot3=7462500,\quad
 A=150m+Km^2,\quad t=75+Km.
$$
Para $m>0$ con $m\equiv1\bmod 7$ y múltiplo de $3\cdot5\cdot199\cdot709\cdot317\cdot71\cdot79$, tomemos
$$
 (C_0,C_1,C_2,C_3,C_4)=3A^2+(-159201,-2401,-1,19999,20287)
$$
donde se suma $3A^2$ en cada coordenada. Las diferencias sucesivas son exactamente $32(4900,75,625,9)$.

Las cinco alturas son coprimas dos a dos. Todo primo común debe dividir una diferencia. Además de dos y siete, los únicos candidatos son los siete primos que hemos exigido que dividan a $m$, como se comprueba factorizando las diez diferencias. Para esos primos $A\equiv0$ y ningún par de las constantes tiene un divisor común distinto de una potencia de siete. Las cinco alturas son impares. Para siete, solo las parejas entre los índices $0,1,3$ tienen diferencias divisibles por siete. En esos índices las constantes son múltiplos de siete, pero $A\equiv150+K\equiv6\bmod7$.

Verificamos las columnas con la convención $Y_i=-D_i$ módulo $C_j$. Para $i<j$ la ecuación es
$$
 Y_i(Y_i+C_j-C_{i+1})\equiv(C_j-C_i)Y_{i+1}\pmod{C_j},
 \qquad Y_j=C_{j+1}-C_j.
$$

* En $j=0$ solo se requiere la diagonal.
* En $j=1$ tomamos $Y_0=32\cdot350\cdot3A/49$ módulo $C_1$. La división es válida porque $7\nmid C_1$. Se usa $(3A/49)^2\equiv3$ y $4900\cdot75=350^2\cdot3$.
* En $j=2$ tomamos $Y_1=32\cdot125\cdot3A$ y $Y_0=16(t-75)$. La primera raíz se comprueba con $3A^2\equiv1\bmod C_2$. La segunda se sigue de $t^2=75^2+KA$ y $K=4\cdot4975\cdot125\cdot3$.
* En $j=3$ basta multiplicar cada solución de (1) módulo $C_3$ por 32 y añadir la diagonal $32\cdot9$.

Para $i\ge4$ fijamos $C_i=C_4$. Aplicamos [`columns_iff`](../lean/Erdos243/Realization.lean) a los negativos de las columnas. Obtenemos $D_0$ arbitrariamente grande y una sucesión infinita con las colas indicadas. En $i<4$ las alturas son numeradores reducidos por coprimalidad consecutiva. En $i=4$ la cola se reduce a una fracción unitaria. El [cálculo exacto](../checks/verificar-243-local.py) incluye también $m=1$, cuya coprimalidad se comprueba directamente.

El ejemplo excluye una inferencia concreta. Aun si se resuelve una columna módulo cada entero positivo y se sabe que aparece dentro de una sucesión válida, puede carecer de solución racional. Una prueba de la conjetura mediante grados pequeños necesita usar más información sobre la sucesión infinita.
