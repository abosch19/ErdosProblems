# Comprobaciones · Checks

[Español](../README.es.md) · [English](../README.md) · [Lean](../lean/README.md)

## Experimentos finitos

Desde la raíz, ejecuta `python3 scripts/check.py` con Python 3.11 o posterior. Solo usa la biblioteca estándar. El [programa](../../../scripts/check.py) comprueba los enlaces locales, lanza cada cálculo por separado con las aserciones habilitadas y compara la salida completa con [expected.txt](expected.txt).

The command above checks local links, runs the finite calculations with assertions enabled and compares their output to the reference transcript. These calculations cover specific identities or ranges of inputs. They cannot establish a statement about all infinite sequences.

| Script | Prueba finita |
| --- | --- |
| [Base](verificar-243.py) | Discriminantes, obstrucciones modulares y caracteres |
| [Alternancia](verificar-243-alternancia.py) | Paridad, representantes y tramos construidos |
| [Cuadrados](verificar-243-cuadrados.py) | Congruencias y bloques de alturas |
| [Cuatro unidades](verificar-243-cuatro.py) | Cruces de récord, divisibilidad y factores de los términos |
| [Desplazados](verificar-243-desplazados.py) | Factores comunes y valores críticos |
| [Exponentes](verificar-243-exponentes.py) | Determinantes de Hankel y órdenes de Padé |
| [Fases](verificar-243-fases.py) | Reciprocidad y transiciones entre estados |
| [Grados](verificar-243-grados.py) | Columnas modulares, productos de polinomios y crecimiento de los saltos de una recta |
| [Gram](verificar-243-gram.py) | Determinantes de bloques, invariantes y agrupación de vectores proporcionales |
| [Independencia](verificar-243-independencia.py) | Coeficientes formales y recuentos de dimensión |
| [Inversión](verificar-243-inversion.py) | Identidades de las inversiones racionales |
| [Soluciones locales](verificar-243-local.py) | Raíces por potencias primas y una órbita con cuatro saltos prescritos |
| [Patrones](verificar-243-patrones.py) | Alturas repetidas, módulos con multiplicidad, suma prescrita e hipótesis de Eisenstein |
| [Primos](verificar-243-primos.py) | Pasos reducidos y persistencia de potencias |
| [Récords](verificar-243-records.py) | Cancelaciones, cotas de cruce y redondeo |
| [Separación](verificar-243-separacion.py) | Cuárticas, retroceso de relaciones afines, denominadores y descomposición de colas |
| [Subseries](verificar-243-subseries.py) | Transformaciones y espacios de diferencias |
| [Tramos](verificar-243-tramos.py) | Identidad para cuatro tramos, congruencia de extremos y divisibilidad de discriminantes |
| [Tres medios](verificar-243-tres-medios.py) | Normas y obstrucciones en el árbol de inversión |
| [Variación](verificar-243-variacion.py) | Identidades cúbicas y restricciones de repetición |

## Verificación formal

El [listado de axiomas](axioms.txt) corresponde a [los teoremas seleccionados](../lean/CheckAxioms.lean). El [informe JSON](lean-report.json) contiene el resultado para la exportación identificada por su [SHA-256](export.sha256). Consulta el [alcance y los comandos de Lean](../lean/README.md).
