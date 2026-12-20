# Notas de investigación · Research notes

[Problema 243](../README.es.md) · [Problem 243](../README.md) · [Lean](../lean/README.md) · [Python](../checks/README.md)

**Borradores en español, pendientes de revisión.** Algunas notas parten de las hipótesis originales y deducen restricciones para un posible contraejemplo. Otras añaden hipótesis de regularidad o estudian modelos finitos. La [formalización](../lean/README.md) señala las afirmaciones que se han comprobado en Lean.

These Spanish drafts are open for review. Each note states its own assumptions. The [Lean project](../lean/README.md) identifies precisely which statements have machine-checked proofs.

## Por dónde empezar

El [criterio de incrementos acotados](../README.es.md) explica la idea de los bloques prohibidos. La nota de [intervalos](erdos-243-intervalos.md) investiga su alcance local. La de [alternancia](erdos-243-alternancia.md) muestra por qué un experimento largo puede resultar engañoso.

Las notas suelen empezar en $a_1$. En Lean la sucesión empieza en $a_0$. Con índices desde 1, la escala $U_n=\prod_{i<n}(a_i^2/a_{i+1})$ satisface $U_n=a_1W_n$, donde $W_n=(\prod_{i<n}a_i)/a_n$. Los saltos de las fracciones reducidas se distinguen de los de las colas sin reducir.

### Colas, divisibilidad y cruces

| Nota | Qué se estudia |
| --- | --- |
| [Tramos proporcionales](erdos-243-tramos.md) | Identidad de extremos, longitudes crecientes y cotas para las colas enteras |
| [Determinantes de Gram](erdos-243-gram.md) | Dos residuos de tamaño raíz cuadrada, una forma cuadrática y estabilización del divisor común |
| [Intervalos](erdos-243-intervalos.md) | Subida máxima necesaria al ganar altura en cualquier intervalo |
| [Dos unidades](../records.es.md) | Criterio verificado en Lean que solo cuenta pasos que baten récord |
| [Cuatro unidades](erdos-243-cuatro.md) | Dos primos persistentes, magnitud de las cancelaciones y factorización |
| [Récords](erdos-243-records.md) | Cancelaciones individuales y acumuladas al cruzar nuevos máximos |
| [Persistencia de primos](erdos-243-primos.md) | Saltos de los numeradores al reducir las fracciones |
| [Fases](erdos-243-fases.md) | Reciprocidad cuadrática en el caso de subidas de tamaño hasta tres |
| [Separación de dos sucesiones](erdos-243-separacion.md) | Reconstrucción del término anterior y coincidencia de colas a partir de una relación lineal pequeña |
| [Factores nuevos](erdos-243-factores.md) | Divisores del término y de algunos desplazamientos |
| [Términos desplazados](erdos-243-desplazados.md) | Factores comunes entre términos consecutivos menos uno |
| [Alternancia](erdos-243-alternancia.md) | Clasificación y construcción de tramos finitos alternantes |

### Criterios de irracionalidad y regularidad

| Nota | Qué se estudia |
| --- | --- |
| [Dos criterios](erdos-243.md) | Correcciones logarítmicas en el cociente de dos términos |
| [Cruces y criba](erdos-243-cruces.md) | Variación local de los incrementos en registros ascendentes |
| [Aproximación](erdos-243-aproximacion.md) | Cocientes muy próximos a números algebraicos sencillos |
| [Cuadrados](erdos-243-cuadrados.md) | Tramos con una misma parte libre de cuadrados |
| [Variación](erdos-243-variacion.md) | Frecuencia necesaria de cambios de salto |
| [Exponente tres medios](erdos-243-tres-medios.md) | Límites de tamaño y variación de incrementos positivos |
| [Inversión](erdos-243-inversion.md) | Diferencia entre tener raíces racionales y tener raíces modulares |
| [Patrones finitos](erdos-243-patrones.md) | Saltos prescritos hasta una potencia común, alturas primas repetidas y grados máximos |
| [Soluciones locales](erdos-243-local.md) | Una columna sin puntos racionales que admite solución para todo módulo y aparece en una órbita |
| [Grados algebraicos](erdos-243-grados.md) | Cuántas columnas pueden tener inversas reales de grado bajo si las colas crecen a una tasa regular |

### Otras series asociadas a la misma sucesión

| Nota | Qué se estudia |
| --- | --- |
| [Independencia](erdos-243-independencia.md) | Relaciones algebraicas para sumas con denominador desplazado |
| [Exponentes](erdos-243-exponentes.md) | Aproximación racional mediante aproximantes de Padé |
| [Subseries](erdos-243-subseries.md) | Particiones arbitrarias y pesos racionales de altura pequeña |
| [Pesos con techo](erdos-243-techos.md) | Independencia algebraica para exponentes enteros y una limitación del método |
| [Telescopado](erdos-243-telescopado.md) | Sumas de funciones racionales que varían con el índice |
