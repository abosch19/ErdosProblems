# Problemas de Erdős

[English](README.md) · **Español**

Este repositorio reúne notas y demostraciones sobre problemas de Erdős. Cada carpeta explica qué se ha demostrado, qué sigue abierto y cómo reproducir las comprobaciones.

| Problema | Avance | Lectura | Verificación |
| --- | --- | --- | --- |
| [#243 · Sumas racionales de recíprocos](problems/243/README.es.md) | Abierto · cinco criterios equivalentes demostrados en Lean | [Resumen de 2 páginas](problems/243/output/pdf/resumen.pdf) · [Notas](problems/243/notes/README.md) | [Lean](problems/243/lean/README.md) · [Pruebas finitas](problems/243/checks/README.md) |

## ¿Qué se ha demostrado?

Para el problema 243, sea $W_n=(\prod_{j<n}a_j)/a_n$. Bajo las hipótesis de Erdős, la recurrencia de Sylvester a partir de cierto índice **equivale** a que los incrementos $W_{n+1}-W_n$ estén acotados superiormente desde algún índice. Se permiten descensos arbitrarios. Queda por deducir esa cota de las hipótesis originales.

Un [segundo criterio verificado](problems/243/companions.es.md) caracteriza la recurrencia mediante la existencia de pesos enteros que dan una suma racional de colas. La existencia de esos pesos también está abierta en general.

La [clasificación de los pesos con parte entera](problems/243/floor.es.md) permite usar una suma concreta. Si $x_n=\sum_{i\ge n}1/a_i$, la recurrencia se cumple exactamente cuando $\sum_n\lfloor a_n/2\rfloor x_{n+1}$ es racional.

El [criterio de los récords](problems/243/records.es.md) usa los numeradores de las colas en forma irreducible. En particular, basta que las subidas que baten récord sean de dos unidades como máximo. Los descensos y las recuperaciones por debajo del récord pueden ser arbitrarios.

La [cota de rango](problems/243/rank.es.md) permite usar varias columnas de pesos. Para dos columnas independientes con sumas racionales, bastan por ejemplo las cotas $|b_{n1}|/a_n\le W_n^{-0.7}$ y $|b_{n2}|/a_n\le W_n^{-0.4}$ desde cierto índice.

Hay además un [resultado de independencia lineal](problems/243/ceiling.es.md) que vale sin hipótesis adicionales. Si $\gamma>0$ es racional y $B_n=\lceil(a_n+1)/W_n^\gamma\rceil$, las sumas de $B_n x_{n+1}$ sobre cualquier partición en conjuntos infinitos son linealmente independientes sobre $\mathbb Q$ junto con el número $1$.

[Basta demostrar la conjetura para suma uno](problems/243/normalization.es.md). Lean verifica que también se puede fijar cualquier suma racional positiva y cualquier prefijo compatible con ella.

Una [construcción finita](problems/243/notes/erdos-243-patrones.md) permite que los numeradores reducidos sigan cualquier patrón finito de saltos no nulos multiplicados por un cuadrado común. [Lean verifica el criterio modular](problems/243/lean/Erdos243/Realization.lean). El argumento de distribución de primos está en papel.

[Leer el argumento](problems/243/README.es.md) · [Examinar el enunciado formal](problems/243/lean/Erdos243/Observable.lean) · [Pregunta original](https://erdosproblemaday.com/problem/243)

## Cómo comprobar los resultados

Desde la raíz, con Python 3.11+ y, para las pruebas formales, [Lean mediante elan](problems/243/lean/README.md).

```sh
python3 scripts/check.py
./problems/243/lean/verify.sh
```

El primer comando revisa los enlaces locales y reproduce los cálculos finitos. El segundo compila la biblioteca de Lean, compara los axiomas usados y vuelve a verificar las pruebas. Las [notas de investigación](problems/243/notes/README.md) son borradores pendientes de revisión independiente.

## Sobre el proyecto

OpenAI Codex preparó las notas, el código y la formalización. La organización se inspira en [dotcsv/ErdosProblems](https://github.com/dotcsv/ErdosProblems). Este proyecto es independiente. Las referencias de cada resultado se encuentran en su carpeta. No se reivindica prioridad ni revisión externa.

Las correcciones son bienvenidas. Indica el archivo, el enunciado o la línea a revisar y, si es posible, un contraejemplo o una comprobación reproducible.
