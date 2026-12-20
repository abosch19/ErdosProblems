# Cruces de niveles y una criba con un número creciente de condiciones

**Problema 243 de Erdős. Segunda nota de trabajo.** Resultado parcial sin revisión independiente. El [enunciado general](https://erdosproblemaday.com/problem/243) no impone las dos hipótesis adicionales del teorema.

## Resultado

Sean $a_n$ enteros positivos estrictamente crecientes, $r_n=a_n^2/a_{n+1}\to1$. Definimos las cantidades observables
$$
 U_n=\prod_{i<n}r_i=\frac{a_1\prod_{i<n}a_i}{a_n},
 \qquad V_n=U_{n+1}-U_n=U_n(r_n-1),\qquad V_n^+=\max(V_n,0).
$$

**Teorema.** Sean $0<\alpha<1$, $0\le b<(1-\alpha)/2$. Supongamos que para ciertas constantes $K,d>0$ y todo $n$ suficientemente grande se cumplen

1. $V_n^+\le \exp(K(\log n)^\alpha)$.
2. Para todo entero $m$ con $0\le n-m\le n/(2+V_n^+)^d$,
   $$
   V_n-V_m\le K\big(\log(2+V_n^+)\big)^{b/\alpha}. \tag{A}
   $$

Si $\sum 1/a_n$ es racional, entonces $a_{n+1}=a_n^2-a_n+1$ para todo $n$ suficientemente grande.

La segunda condición restringe las subidas locales. En la prueba solo se necesita en los índices en que $V_n$ alcanza un nuevo máximo. En particular no se supone que $V_n$ sea monótona.

**Corolario.** Para los mismos $\alpha,b$, escribamos $t=\log n$. Si
$$
 r_n=1+\frac1n+\frac{\alpha}{nt^{1-\alpha}}
             +O\!\left(\frac{t^b}{n\exp(t^\alpha)}\right), \tag{B}
$$
entonces $\sum 1/a_n$ es irracional. Por ejemplo, sirven $\alpha=1/2$ y cualquier $0\le b<1/4$. En esta familia $V_n$ crece más rápidamente que cualquier potencia de $\log n$.

Para deducirlo, sumamos los logaritmos. La diferencia entre $\log r_n$ y el incremento de $\log n+(\log n)^\alpha$ es $O(n^{-2}+t^b e^{-t^\alpha}/n)$, absolutamente sumable. Por tanto $U_n/n\sim k\exp(t^\alpha)$ para un $k>0$. En particular,
$$
 V_n=F_n+O(t^b),\qquad F_n=(U_n/n)(1+\alpha t^{\alpha-1}).
$$
Se tiene $F_{n+1}/F_n=1+O(1/n)$. Para $0\le n-m\le n/(2+V_n^+)^2$ resulta $F_n-F_m=O(1)$ por multiplicación de esos cocientes. Como $\log(2+V_n^+)\sim t^\alpha$, esto da (A) con $d=2$. La recurrencia final daría $r_n-1=O(1/a_n)=o(1/n)$ por el crecimiento al menos geométrico, en contradicción con (B).

La familia es realizable. Se puede redondear hacia arriba $a_n^2/(1+1/n+\alpha/(n(\log n)^{1-\alpha}))$ a partir de un término suficientemente grande. El error en $r_n$ es $O(a_n^{-2})$.

## 1. Estados enteros

Suponemos racionalidad con denominador $q>0$ y usamos los estados de [Koizumi](https://arxiv.org/abs/2504.05933),
$$
 D_n=q\prod_{i<n}a_i,\qquad C_n=D_n\sum_{i\ge n}1/a_i,\qquad h_n=C_{n+1}-C_n.
$$
Son enteros por sustracción del prefijo. Se cumple
$$
 C_{n+1}=a_n C_n-D_n,\quad D_{n+1}=a_nD_n,\quad
 D_n(D_n+C_{n+1})=C_nD_{n+1}. \tag{1}
$$
Como $r_n\to1$, se tiene $U_n=\exp(o(n))$ y $a_{n+1}\ge 2a_n$ finalmente. La cola desde $n+1$ es $O(a_n^{-2})$. De aquí
$$
 C_n=(q/a_1)U_n+o(1),\qquad h_n=(q/a_1)V_n+o(1).
$$
Además $h_n/C_n\to0$. Por la primera hipótesis y suma de incrementos positivos, $C_n\le n^{1+o(1)}$.

Recordemos por qué basta descartar que los $h_n$ no estén acotados superiormente. Si $h_n\le J$ para un entero positivo $J$ y $C_n$ es acotado, $h_n$ se anula finalmente por integridad. Entonces $D_n=(a_n-1)C_n$ y (1) da la recurrencia pedida. Si $C_n$ no es acotado, hay infinitos saltos positivos. Los $\gcd(C_n,D_n)$ crecen en divisibilidad y dividen a $h_n$, por lo que acaban estabilizándose en un entero $\le J$. Al dividir ambos estados por él, los estados siguen satisfaciendo (1) y son coprimos. Cada multiplicador $a_n$ posterior es coprimo con el segundo estado, o el primo común dividiría ambos estados siguientes. Así los multiplicadores posteriores son coprimos dos a dos. Elegimos $J$ primos diferentes que dividan a multiplicadores de esta cola. Una vez incorporados al segundo estado, por el teorema chino del resto hay un bloque de $J$ enteros consecutivos, por encima del primer estado actual, cada uno divisible por uno de esos primos. El primer estado no puede entrar en el bloque ni saltarlo, incluso si hay descensos. Esto contradice que no esté acotado. Este argumento de aumentos acotados procede de [Cook](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf).

Supondremos pues $V_n$ no acotada superiormente. Usaremos una observación de [DotCSV, §1](https://erdosproblemaday.com/submission/vn8hxe). Para todo $\eta>0$ pequeño hay $P$ libres de cuadrados arbitrariamente grandes tales que
$$
 Q=\max\{p\text{ primo}:p\mid P\}\le P^{1/2+\eta},
 \qquad P\mid D_n\quad(n>P^2). \tag{2}
$$
En efecto, $D_{m+1}/\operatorname{mcm}(q,a_1,\ldots,a_m)$ divide a $C_{m+1}$ al eliminar denominadores. Cada término mayor que uno que no aporta un primo nuevo multiplica este cociente al menos por dos. Así solo $O(\log m)$ términos no aportan primo nuevo. Elegimos uno nuevo por término cuando es posible, descartamos los $\le\sqrt m$ y ordenamos los restantes $p_1<\cdots<p_j$, $j=m-o(m)$. Las sumas $S_i=\sum_{l\le i}\log p_l$ satisfacen $S_j=O(2^m)$ porque $a_{n+1}\le 2a_n^2$ finalmente. Si $\log p_i>(1/2+\eta)S_i$ para todos los índices, se tendría $S_i>S_{i-1}/(1/2-\eta)$ para $i\ge2$, contradicción. El producto hasta un índice donde no se cumpla la desigualdad sirve, pues excede $\sqrt m$.

## 2. Parámetros y congruencias que probaremos

Fijamos parámetros
$$
 b<\beta<\gamma/2,\qquad \gamma<1-\alpha,\qquad
 \ell=\beta(1/2+\eta)<\gamma/4.
$$
Esto es posible eligiendo $\eta>0$ pequeño. Tomamos $P$ de (2), $T=P^{1/\beta}$, $Y=\exp(T^\alpha)$, $z=\exp(T^\gamma)$, $w=T^{20}$. Así $Q\le T^\ell$. Todas las constantes están fijas al hacer crecer $T$.

Para cada par de saltos diferentes $u,v$ introducimos
$$
 A=uv,\quad B=v(5v+4u),\quad E=-v(3v+4u).
$$
Si $h_{j-1}=u$ y $h_j=v$, para todo primo $p\mid C_j$ la ecuación (1) da $D_{j-1}^2\equiv uv\pmod p$, pues $C_{j-1}\equiv-u$ y $D_j\equiv-v$. Si además $h_{j+1}=v$, para $p\mid C_{j+1}$ obtenemos $D_j^2\equiv v^2$ y
$$
 D_{j-1}(D_{j-1}-v)\equiv-(u+v)D_j\pmod p.
$$
Los dos discriminantes posibles de esta última cuadrática son $B$ y $E$. En consecuencia el primer salto del tramo excluye los primos para los que $A$ es no cuadrado, y el segundo excluye aquellos para los que tanto $B$ como $E$ son no cuadrados. Son pruebas en **dos alturas distintas**.

## 3. Elección simultánea de un nivel

Para cualquier constante fija $L>0$ existe un entero $H\in[Y,2Y]$ a distancia mayor que $L T^b$ de todo múltiplo de $P$, tal que para **todos** los enteros distintos $u,v\in[H-LT^b,H+LT^b]$,
$$
 \sum_{\substack{w<p\le z\\ (A/p)=-1}}\frac1p
     =(\gamma/2+o(1))\log T,\qquad
 \sum_{\substack{w<p\le z\\ (B/p)=(E/p)=-1}}\frac1p
     =(\gamma/4+o(1))\log T. \tag{3}
$$
Aquí $(\cdot/p)$ es el símbolo de Legendre. Demostramos la uniformidad con un argumento de segundo momento y otro de ortogonalidad. No necesitamos Chebotarev uniforme en extensiones de grado creciente.

Fijemos desplazamientos $u=H+x$, $v=H+y$. En las sumas de caracteres aparecen, aparte de los primos que dividen los factores, las cuatro formas
$$
 uv,\quad v(5v+4u),\quad -v(3v+4u),\quad -(5v+4u)(3v+4u).
$$
La última representa $BE$ quitando el cuadrado $v^2$. Cada forma $F(H)$ es, salvo signo, producto de dos formas lineales de pendientes positivas acotadas y determinante no nulo $O_L(T^b)$, pues $x\ne y$. La masa recíproca de los primos $>w$ que dividen alguno de los factores es $O(\log Y/w)=o(1)$.

**Primos hasta $Y^{1/10}$.** Promediamos sobre $H$ entero uniforme en $[Y,2Y]$. Para cada $p>w$ la media completa módulo $p$ de $(F(H)/p)$ tiene valor absoluto $1/p$. En efecto, el cociente de las dos formas lineales recorre todos los residuos salvo uno al omitir el polo, y la contribución en el polo es cero. Para $p\ne p'$ la media de su producto en nuestro intervalo es la media completa por el teorema chino del resto más $O(pp'/Y)$. Para $p=p'$ usamos la cota trivial. Por tanto
$$
 \mathbb E_H\left|\sum_{w<p\le\min(z,Y^{1/10})}\frac{(F(H)/p)}p\right|^2
       \ll 1/w+Y^{-4/5}.
$$
Tras sumar sobre $O_L(T^{2b})$ pares y las cuatro formas, todos estos valores absolutos son $\le1$ salvo para $o(Y)$ niveles.

**Primos mayores que $Y^{1/10}$.** Damos los detalles porque el extremo $z$ puede exceder cualquier potencia fija de $Y$. Para cada entero libre de cuadrados con signo $d'$, $0<|d'|\le Y^3$, sea $\chi_{d'}(n)=(d'/n)$ para $n$ impar positivo, cero si es par. Por reciprocidad cuadrática es un carácter real de período $4|d'|$. Para dos índices diferentes el producto es un carácter no principal, pues la parte libre de cuadrados de su producto no es 1. Más explícitamente, si queda un primo impar se puede variar el residuo en él manteniendo fijos los demás y el residuo módulo 8. Si solo queda $-1,2$ o $-2$ se varía el residuo módulo 8. Así las sumas incompletas de los productos de dos caracteres diferentes están acotadas por $16Y^6$, usando un período común.

Dividimos el rango en $O(1+T^\gamma)$ intervalos $(M,2M]$, con posible truncamiento del último, $M\ge Y^{1/10}$. Sea $r=200$. Escribimos
$$
 \left(\sum_{M<p\le\min(2M,z)}\frac{\chi_{d'}(p)}p\right)^r
      =\sum_{n\le (2M)^r} b_n\chi_{d'}(n).
$$
Los coeficientes se anulan para $n\le M^r$ y $|b_n|\le r!/n$ por factorización única, por lo que $\sum |b_n|^2\ll_r M^{-r}$. La matriz con filas $(\chi_{d'}(n))_{n\le(2M)^r}$ tiene matriz de Gram de filas con suma absoluta por fila a lo sumo $(2M)^r+O(Y^9)\ll_r M^r$. Esta cantidad acota el cuadrado de la norma de operador. Multiplicando por el vector de coeficientes resulta
$$
 \sum_{d'}\left|\sum_{M<p\le\min(2M,z)}
                      \frac{\chi_{d'}(p)}p\right|^{2r}\ll_r 1.
$$
Por tanto, salvo $T^{O(1)}$ índices $d'$ en la unión de todos los bloques, cada suma de bloque es $\le T^{-3}$ en valor absoluto. La suma total para esos índices no excepcionales es $o(1)$.

Para cada forma $F$ y cada $d'$ excepcional hay a lo sumo $Y^{1/2+o(1)}$ valores de $H$ cuya parte libre de cuadrados con signo en $F(H)$ sea $d'$. En efecto, la parte libre de cuadrados del primer factor lineal positivo divide el producto $|d'|\cdot|\det|$. Todo primo que aparece con exponente impar en ese factor y no divide a $d'$ divide también al otro factor y por ello al determinante. Hay $Y^{o(1)}$ divisores del producto, que es $\le Y^4$, por la cota elemental del número de divisores. Para cada uno, el primer factor es ese divisor por un cuadrado de tamaño $O(Y)$, lo que deja $O(\sqrt Y)$ opciones. Como $T^{O(1)}=Y^{o(1)}$, se excluyen en total $o(Y)$ niveles. Los caracteres de $F(H)$ y de su parte libre de cuadrados coinciden fuera de los primos divisores ya descartados.

Finalmente excluimos los niveles a distancia $\le L T^b$ de múltiplos de $P$, que son $o(Y)$ porque $\beta>b$. Para cualquier nivel restante, cada una de las cuatro sumas de caracteres ponderadas es $o(\log T)$. Por el [teorema de Mertens para los recíprocos de los primos](https://web.williams.edu/Mathematics/lg5/mertens.pdf),
$\sum_{w<p\le z}1/p=\gamma\log T+o(\log T)$. Al desarrollar $(1-(A/p))/2$ y $(1-(B/p))(1-(E/p))/4$ se obtiene (3).

## 4. El primer cruce da muchas alturas distintas

Elegimos $N$ mínimo tal que $(q/a_1)V_N\ge H$. Entonces $\log N\gg T$, por la primera hipótesis. Además $(q/a_1)V_N=H+O(T^b)$. Para ver que (A) se aplica a $m=N-1$, la primera hipótesis da $(2+V_N^+)^d=N^{o(1)}$. Por tanto el exceso sobre $H$ está acotado por una constante por $(\log(2+V_N^+))^{b/\alpha}$, que es $o(V_N^+)$. Primero se deduce $(q/a_1)V_N\le 2H$ y luego la cota indicada.

Fijamos $D>d+1$. En el intervalo entero $I=[N-\lfloor N/H^D\rfloor,N]$, la minimalidad de $N$, (A) y $h_m=(q/a_1)V_m+o(1)$ dan
$$
 |h_m-H|\le L T^b .
$$
La constante $L$ depende únicamente de los datos fijos del problema, no de la elección de $H\in[Y,2Y]$, y se toma con este valor en el §3. Todos los saltos son positivos en $I$. Hasta el cruce, $h_m\le H+O(1)$ para $m<N$ al aumentar la constante para los primeros índices. Por tanto $C_m\le X=4NH$ en $I$ para $T$ grande.

Ningún tramo de saltos constantes dentro de $I$ tiene longitud $\ge Q$. De lo contrario, si su valor $v$ no fuera divisible por algún primo $p\mid P$, entre las primeras $p$ alturas del tramo una sería divisible por $p$. También $D_j$ lo sería por (2), pues todo $j\in I$ supera $P^2$. De (1) se deduciría $p\mid v$. Esto obliga a $P\mid v$, imposible por la elección de $H$.

## 5. Criba de longitud creciente

Sea $k=\lceil K_1 T^\alpha/\log T\rceil$, con $K_1$ fijo que elegiremos al final. Para cada inicio en la primera mitad de $I$, anotamos los valores y longitudes de $k+1$ tramos sucesivos de saltos constantes, cortando el primero por la izquierda si procede. Caben porque $(k+1)Q=o(N/H^D)$. Cada inicio da una altura $C_m$ distinta.

Fijada una descripción, aplicamos a los últimos $k$ tramos las pruebas del §2, en la primera posición y también en la segunda si el tramo tiene longitud al menos dos. Sea $j$ el número de estos tramos de longitud al menos dos. Las alturas evaluadas son $C_m+s_i$, con $s_i$ sumas de saltos. Los desplazamientos son distintos y a lo sumo $2(k+1)QH$.

Para $w<p\le z$ sea $g(p)$ el número de clases prohibidas para $C_m$ módulo $p$. Al sumar las contribuciones de (3) hay que tener en cuenta las colisiones de desplazamientos. Para cada par su diferencia es no nula y tiene logaritmo en valor absoluto $O(T^\alpha)$, por lo que la masa recíproca de sus divisores primos mayores que $w$ es $O(T^\alpha/w)$. La pérdida total es $O(k^2T^\alpha/w)=o(1)$. Así
$$
 S=\sum_{w<p\le z}g(p)/p
   =(\gamma k/2+\gamma j/4+o(k))\log T. \tag{4}
$$
La estimación es uniforme en las descripciones.

Truncamos inclusión-exclusión en un orden par $r_0$ próximo a $100k\log T$, por exceso. Por Bonferroni se obtiene una cota superior para las alturas iniciales admisibles entre 1 y $X$. Cada término de módulo producto de primos tiene error de redondeo a lo sumo el producto de los $g(p)$ correspondientes. El error total es a lo sumo $(1+2kz)^{r_0}=\exp(O(T^{\alpha+\gamma}))=X^{o(1)}$, pues $\alpha+\gamma<1$ y $\log N\gg T$. Al completar el producto principal, el error dividido por $X$ es a lo sumo $\sum_{l>r_0} S^l/l!$. Como $S\le 2k\log T$ para $T$ grande, esta cola es $\le \exp(-2S)$ por $l!\ge(l/e)^l$. El producto completo es $\le\exp(-S)$. Aquí $S=O(T^\alpha)=o(\log X)$, de modo que el número de alturas admisibles para la descripción es
$$
 \le X T^{-\gamma k/2-\gamma j/4+o(k)}.
$$

El primer tramo admite $O(T^{b+\ell})$ opciones. Fijadas las posiciones de los $j$ tramos largos, hay como máximo $(O(T^b))^k T^{\ell j}$ opciones para los demás valores y longitudes, y las posiciones admiten a lo sumo $2^k$ opciones. Dado que $\ell<\gamma/4$, al sumar las cotas se obtiene
$$
 N/H^D\ll X T^{-(\gamma/2-b)k+o(k)}.
$$
Sustituir $X=4NH$ y $\log H=T^\alpha+O(1)$ da
$$
 (\gamma/2-b)K_1\le D+1+o(1).
$$
Tomamos $K_1>(D+1)/(\gamma/2-b)$ y hacemos crecer $P$. La contradicción demuestra el teorema.

## 6. Versión en promedio y condición necesaria sin hipótesis de velocidad

Se puede admitir que haya descensos aislados mucho mayores que la banda. En esta sección sean $0<\alpha<1$, $0\le b<(1-\alpha)/3$ y $d,K>0$ fijos.

**Versión en promedio.** Se mantiene la conclusión del teorema conservando la hipótesis 1 y reemplazando (A) por la condición siguiente únicamente en los nuevos máximos positivos de $V_n$. Si $J_n=\lfloor n/(2+V_n^+)^d\rfloor$, pedimos para los máximos suficientemente tardíos
$$
 \frac1{J_n}\sum_{i=1}^{J_n}(V_n-V_{n-i})
       \le K(\log(2+V_n^+))^{b/\alpha}. \tag{C}
$$
La hipótesis 1 asegura que $J_n\to\infty$.

Damos primero una condición necesaria que se puede aplicar **sin** las hipótesis 1 y 2. Supongamos solo las hipótesis originales de Erdős y que la recurrencia final falla. Por el §1 los incrementos $h_n$ son no acotados superiormente. La propiedad (2) sigue siendo válida. En su demostración basta reemplazar $O(\log m)$ por $o(m)$, ya que $C_{m+1}=\exp(o(m))$ y solo se usa que $j=m-o(m)$.

Tomemos $b<\beta$, $\eta>0$ y $\gamma<1-\alpha$ tales que, poniendo $\ell=\beta(1/2+\eta)$, se cumpla
$$
 b+\ell<\gamma/2.
$$
Existen por la restricción sobre $b$. Usamos de nuevo $P,T,Y,Q,w,z$ de los §§1 y 2. Para todo $c_0>0$ y $D>0$ fijos, salvo $o(Y)$ niveles enteros $H\in[Y,2Y]$, el primer índice $N$ con $h_N\ge H$ cumple al menos una de las dos alternativas siguientes para $T$ grande.

* $\log N<c_0 T$.
* Para **todo** intervalo entero $I\subseteq[1,N-1]$ de longitud $M\ge N/H^D$ se tiene
  $$
  \frac1M\sum_{m\in I}(H-h_m)>K T^b. \tag{D}
  $$

Es decir, si tarda en cruzar el nivel, antes del cruce no puede mantenerse cerca de él en promedio durante un intervalo tan largo. Las alternativas se afirman para las escalas $T$ obtenidas de (2), que forman un conjunto no acotado.

**Prueba de las alternativas.** Supongamos que ambas fallan y fijemos un intervalo testigo. Todos los déficits $H-h_m$ son positivos en él. Podemos tomar su segunda mitad, de longitud $M'\ge M/2$, donde la media es a lo sumo $2KT^b$. Así los índices ya exceden $P^2$ porque $M\ge N/H^D$ y $\log N\ge c_0T$. En esa mitad las alturas aumentan en total al menos $(H-2KT^b)M'$ contando el último salto. Cada récord estricto relativo al inicio de la mitad sube el máximo en menos de $H$. Por ello hay $(1-o(1))M'$ posiciones con alturas récord distintas.

Pongamos $k=\lceil K_1 T^\alpha/\log T\rceil$ y $W=4(k+1)Q$. Sumando por ventanas de $W$ saltos vemos que al menos $M'/2$ de esos récords, para $T$ grande, inician una ventana completa con
$$
 \sum_{i=0}^{W-1}(H-h_{m+i})\le 8KWT^b. \tag{6}
$$
En efecto, cada déficit aparece en a lo sumo $W$ ventanas y se pierden a lo sumo $W=o(M')$ posiciones finales. Todos los saltos de la ventana pertenecen a $[H-T^3,H]$ y son positivos, por (6) y $\alpha+\ell+b<3$.

En el §3 la prueba de (3) vale simultáneamente para $|x|,|y|\le T^3$. Hay $O(T^6)$ pares, el determinante es $O(T^3)$ y $w=T^{20}$ sigue bastando. La condición de evitar múltiplos de $P$ se impone **por separado**, solo a distancia $\le 32KT^b$ de $H$, lo cual todavía descarta $o(Y)$ niveles. Así, fuera de $o(Y)$ niveles, cualquier tramo de longitud $\ge Q$ tiene salto divisible por $P$, por (1) y (2), y cuesta más de $32KT^b$ de déficit por posición. Estos tramos ocupan a lo sumo $W/4$ de la ventana. Como los demás tramos tienen longitud menor que $Q$, hay más de $k+1$ tramos, incluso al cortar el primero y el último en los bordes.

Describimos los primeros $k+1$ tramos por longitudes $m_i\ge1$ y déficits enteros $e_i=H-v_i\ge1$ donde $v_i$ es su salto. Por (6),
$$
 \sum_{i=0}^k m_i e_i\le 32K(k+1)QT^b .
$$
Con $Z=32KQT^b$ el número de descripciones no excede
$$
 e^{k+1}\left(\sum_{m,e\ge1}\exp(-me/Z)\right)^{k+1}
 \ll \big(O(Z\log(2Z))\big)^{k+1}
 \le T^{(b+\ell+o(1))(k+1)}.
$$
Para la cota intermedia, sumamos primero en $e$ y separamos $m\le Z$, donde $1/(\exp(m/Z)-1)\le Z/m$, y $m>Z$, donde la cola es $O(Z)$.

Usamos ahora solo la primera prueba de cada cambio de salto. En (4) se tiene $S=(\gamma/2+o(1))k\log T$. Los desplazamientos están acotados por $WH$, por lo que la misma cota para colisiones y la misma truncación funcionan. Todas las alturas anteriores al primer cruce son $\le C_1+NH\le 4NH$. El argumento del §5 da
$$
 N/H^D \ll NH\, T^{-(\gamma/2-b-\ell)k+o(k)}.
$$
Tomar $K_1>(D+1)/(\gamma/2-b-\ell)$ da la contradicción. La elección de los niveles excepcionales no dependió del intervalo ni de $N$.

**Deducción de la versión en promedio.** Bajo la hipótesis 1 y (C), supongamos que falla la recurrencia. Elegimos un nivel no excepcional como antes, y ahora llamamos $n$ al primer índice tal que $(q/a_1)V_n\ge H-2$. Por la hipótesis 1 se tiene $\log n\gg T$. Por (C), como todos los valores anteriores están por debajo del umbral, el exceso sobre $H-2$ es $O(T^b)$, usando primero que es $o(V_n)$ como en el §4. Por tanto $h_n\ge H-3$ pero el primer cruce de $h$ por $H$ podría ser mucho más tardío. Para evitar este desfase aplicamos directamente la prueba por ventanas al intervalo $[n-J_n,n-1]$ con centro $H$. Todos los incrementos anteriores a $n$ son menores que $H$ para $T$ grande, por $h_m=(q/a_1)V_m+o(1)$ y la acotación del prefijo fijo. En ese intervalo la media de $H-h_m$ es $O(T^b)$ por (C) y $(q/a_1)V_n\ge H-2$. Su longitud supera $n/H^{d+1}$. La prueba de las alternativas solo usó que los incrementos anteriores eran menores que $H$, que el índice final era suficientemente grande y que el intervalo tenía la longitud y la media indicadas. Funciona pues con $n$ en lugar de $N$, eligiendo las constantes del argumento para estas cotas. Esto concluye la demostración.

## Alcance del resultado

El argumento admite subidas irregulares y el §6 da una restricción sobre todo posible contraejemplo. Sin embargo, el límite $r_n\to1$ da por sí solo $V_n=o(U_n)$ y $U_n=\exp(o(n))$. No he demostrado que esas cotas obliguen a un cruce tardío con déficit medio pequeño. Por eso las alternativas del §6 aún no implican la conjetura completa.
