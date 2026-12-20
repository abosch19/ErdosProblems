# Cuándo pueden alternar dos numeradores en el problema 243

**Resultado finito.** Esta nota describe exactamente qué parejas de numeradores permiten alternancias arbitrariamente largas. La prueba incluye un recuento y una forma de hacer que, al acabar el tramo, la serie siga la recurrencia de Sylvester. No se construye una órbita infinita que contradiga [la conjetura](https://erdosproblemaday.com/problem/243).

Usamos las colas enteras de [Koizumi](https://arxiv.org/abs/2504.05933). Hay una construcción previa de [tramos con incremento constante](https://erdosproblemaday.com/report/243). Aquí el incremento cambia de signo en cada paso y el intervalo de alturas se mantiene fijo al aumentar la longitud.

## Criterio

Sean $P,Q$ enteros positivos distintos. Pongamos $g=\gcd(P,Q)$, $p=P/g$ y $q=Q/g$. Consideramos
$$
 D_{i+1}=a_iD_i,\qquad C_{i+1}=a_iC_i-D_i,\qquad a_i,C_i,D_i\in\mathbb Z_{>0}. \tag{1}
$$
Hay tramos $C_1,\ldots,C_{L+1}$ que alternan entre $P$ y $Q$, para longitudes $L$ arbitrariamente grandes, **si y solo si todos los primos que dividen $pq$ son congruentes con 1 módulo 4**. Para la necesidad bastan cinco transiciones. Se permite que uno de los valores reducidos sea 1.

Se puede prescribir el valor inicial y terminar en $C_{L+1}\mid D_{L+1}$, con los $a_i$ estrictamente crecientes y tan grandes como se quiera. Si $|P-Q|<\min(P,Q)/2$ son tramos del algoritmo de redondeo al entero más próximo, sin empates. En ese caso $|C_{i+1}-C_i|/C_i\le |P-Q|/\min(P,Q)$.

Por tanto, la menor separación posible para dos valores distintos que se alternan arbitrariamente es **4**, incluso si se exige que los cocientes anteriores sean tan pequeños como se quiera.

## Demostración

Como $D_1=a_1 C_1-C_2$, podemos dividir $C_i,D_i$ por $g$ en todo el tramo. Escribamos $c_i$ para los valores alternados $p,q$. La recurrencia entre dos multiplicadores consecutivos se obtiene eliminando $D_i$ y usando $c_{i+2}=c_i$:
$$
 a_{i+1}=\frac{c_i(a_i^2+1)}{c_{i+1}}-a_i,\qquad 1\le i<L. \tag{2}
$$
Dado $a_1$, esto equivale a (1) en el tramo al tomar $D_1/g=c_1a_1-c_2$. La integridad exige $a_i^2\equiv-1\pmod{c_{i+1}}$. Todo primo impar que divide a un módulo interior es, por tanto, 1 módulo 4.

Si un módulo interior $c_j$ es par, entonces $a_{j-1}$ es impar y $2\parallel c_j$. El entero $(a_{j-1}^2+1)/c_j$ es impar, de modo que (2) da $a_j$ par. El siguiente multiplicador $a_{j+1}$, si está definido por (2), es también par, pues $c_j$ es par y $c_{j+1}$ impar. Esto impide la congruencia $a_{j+1}^2\equiv-1\pmod{c_{j+2}}$ cuando $c_{j+2}$ vuelve a ser un módulo interior par. Para $L\ge5$, entre los cuatro módulos interiores $c_2,\ldots,c_5$ se repite cada valor. Queda probada la necesidad.

Para la suficiencia supongamos que todos los primos de $pq$ son 1 módulo 4. Fijemos $L\ge1$ y la orientación del tramo. En cada etapa $j<L$ podemos elegir libremente una raíz de $-1$ módulo $c_{j+1}$ para $a_j$. Existen tales raíces por el criterio de Euler, el levantamiento de raíces simples a potencias de primos impares y el teorema chino del resto. Para módulo 1 usamos su única clase.

Veamos que las elecciones son independientes. Sea $M_j=\prod_{i=2}^{j}c_i$, con $M_1=1$. Tras fijar los residuos de $a_i$ para $i<j$, los valores admitidos de $a_1$ forman una clase módulo $M_j$. La afirmación es inmediata para $j=1$. Al sustituir $a_1$ por $a'_1=a_1+tM_j$, las diferencias dadas por (2) satisfacen
$$
 a'_i-a_i=t\left(\prod_{k=i+1}^j c_k\right)
 \prod_{k=1}^{i-1}\big(c_k(a'_k+a_k)-c_{k+1}\big),\qquad i\le j. \tag{3}
$$
Esta identidad demuestra por inducción que se conservan los residuos anteriores y la integridad. Para $i=j$, el segundo producto es una unidad fija módulo $c_{j+1}$, independiente de $t$. En efecto, cada factor con $c_k=c_{j+1}$ se reduce a $-c_{k+1}$. Para los demás factores se tiene $c_{k+1}=c_{j+1}$ y $a'_k\equiv a_k$ módulo $c_{j+1}$, de modo que el factor se reduce a $2c_k a_k$, también una unidad. Así $a'_j$ recorre todas las clases módulo $c_{j+1}$ biyectivamente al variar $t$ módulo $c_{j+1}$. Cualquier elección en esta etapa selecciona una clase módulo $M_{j+1}$, como se requería.

En el último paso, $j=L$, podemos imponer $a_L\equiv0\pmod{c_{L+1}}$. Entonces
$$
 D_{L+1}/g=a_L(c_La_L-c_{L+1})
$$
es divisible por $c_{L+1}$. Tomamos un representante de la clase final de $a_1$ tan grande que $D_1>0$ y $a_1>3\max(p/q,q/p,1)$. Por (2), todos los $a_i$ del tramo crecen estrictamente. Al llegar a $L+1$, la cola es $1/m$ con $m=D_{L+1}/C_{L+1}$. Se tiene $m=a_L(c_La_L/c_{L+1}-1)>a_L$. Al elegir $a_{L+1}=m+1$ y después la recurrencia de Sylvester obtenemos una serie creciente de suma $C_1/D_1$, por telescopaje de (1) y de la cola final. Si $g=1$, el estado inicial ya es reducido. Para $g>1$ se ha usado una representación sin reducir.

La afirmación de redondeo se sigue de $D_i/C_i=a_i-1-(C_{i+1}-C_i)/C_i$. Ambos valores reducidos son 1 módulo 4, por lo que la separación sin reducir es al menos $4g$. Para realizar la separación 4 tomemos, para $b$ positivo múltiplo de 3,
$$
 p=b^2+(b+1)^2,\qquad q=(b+2)^2+(b-1)^2=p+4.
$$
Son impares y coprimos. Cada uno es una suma de dos cuadrados coprimos, pues $\gcd(b+2,b-1)\mid3$ y $3\nmid b-1$. Todo primo divisor admite así una raíz de $-1$. Al crecer $b$, los errores relativos están acotados por $4/p\to0$.

## Recuento exacto

Si $p,q$ verifican el criterio, sea $\rho(m)=2^{\omega(m)}$ el número de raíces de $-1$ módulo cada $m\in\{p,q\}$, donde $\omega$ cuenta primos distintos. Hay exactamente
$$
 \prod_{i=2}^L\rho(c_i)
$$
clases de $a_1$ módulo $M_L$ que hacen enteros todos los multiplicadores del tramo. Si se exige además $C_{L+1}\mid D_{L+1}$, hay
$$
 \left(\prod_{i=2}^L\rho(c_i)\right)
 \prod_{\ell^e\parallel c_{L+1}}\ell^{\lfloor e/2\rfloor}
$$
clases módulo $M_{L+1}$, donde $\ell$ recorre los primos. En efecto, la condición final equivale a $a_L^2\equiv0\pmod{c_{L+1}}$ y la última aplicación de (3) permite contar todas sus soluciones. En cada clase se descartan, si hace falta, los representantes iniciales demasiado pequeños.

**Límite del resultado.** El entero inicial puede cambiar con $L$. Aunque los dos numeradores permanezcan fijos y las clases admisibles sean cada vez más escasas, esta cuenta no excluye por sí misma que un entero dado satisfaga infinitas condiciones compatibles. Una alternancia infinita entre dos valores distintos tampoco tendría errores relativos tendiendo a cero.
