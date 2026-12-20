# Lean 4 · Erdős 243

[English overview](../README.md) · [Resumen en español](../README.es.md) · [Axiom audit](../checks/axioms.txt)

**Scope.** The formal proof covers bounded rises, [reduced numerator records](../records.md), rational weighted sums, [the rank bound](../rank.md), [interval identities](../notes/erdos-243-tramos.md), [modular columns and affine branches](../notes/erdos-243-grados.md), the [classification for floor weights](../floor.md) and [linear independence for partitions with ceiling weights](../ceiling.md). `Erdos243.Conjecture` is a definition. The library does not contain a proof of that proposition.

**Alcance.** La biblioteca demuestra cinco equivalencias mediante una cota para los incrementos, [los récords de los numeradores](../records.es.md), [una segunda suma racional](../companions.es.md), [el rango de varias sumas](../rank.es.md) y [una suma con partes enteras](../floor.es.md). También verifica lemas sobre [extremos de intervalos y divisibilidad](../notes/erdos-243-tramos.md) y sobre [columnas modulares y ramas afines](../notes/erdos-243-grados.md). El argumento que produce la recta a partir de muchas columnas de grado bajo queda fuera de esta formalización. Además demuestra [la independencia lineal de las sumas con techo](../ceiling.es.md). La conjetura completa sigue abierta. Los módulos de Lean se pueden compilar sin ejecutar los experimentos de Python.

[Finite patterns](../notes/erdos-243-patrones.md) use a formal criterion for simultaneous residues with repeated factors and a formal degree test. The arguments using prime distribution and the prescribed prefix are on paper. [The example soluble modulo every positive integer](../notes/erdos-243-local.md) is verified in Lean, with its embedding in a family of orbits proved on paper.

## Build and replay / Compilar y verificar

Install [elan](https://github.com/leanprover/elan) and Git. From this directory, the [toolchain](lean-toolchain) and [manifest](lake-manifest.json) select Lean and mathlib v4.37.1. On a fresh checkout, download the compiled dependencies for the imports and then run the checks.

```sh
lake exe cache get Mathlib.Analysis.SpecificLimits.Normed Mathlib.Data.Nat.ChineseRemainder Mathlib.Data.Int.Cast.Lemmas Mathlib.Data.Nat.GCD.Basic Mathlib.Order.Filter.AtTopBot.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.LinearCombination Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Tactic.GCongr Mathlib.Algebra.Order.Ring.Abs Mathlib.Topology.Instances.Rat Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.Nat.Prime.Defs Mathlib.RingTheory.Coprime.Lemmas Mathlib.RingTheory.Polynomial.Eisenstein.Criterion Mathlib.RingTheory.Polynomial.GaussLemma Mathlib.FieldTheory.IntermediateField.Adjoin.Basic Mathlib.NumberTheory.LegendreSymbol.Basic Mathlib.Data.Nat.Factorization.Induction Mathlib.Data.Rat.Squarefree Mathlib.Data.ZMod.Basic Mathlib.Analysis.PSeries Mathlib.Data.Rat.Lemmas
./verify.sh
```

El primer comando descarga las dependencias precompiladas. Si se omite, Lake puede tardar mucho en compilarlas. El [script](verify.sh) compila la biblioteca, consulta los axiomas de los teoremas seleccionados, compara la salida con el registro y ejecuta `leanchecker`. También se puede llamar al script desde la raíz del repositorio.

## Proof map / Mapa de pruebas

| Module | Key declarations |
| --- | --- |
| [State](Erdos243/State.lean) | `Orbit`, `Sylvester`, `jump_identity`, `square_congruence`, `sylvester_of_late_zero`, `escapes` |
| [Tails](Erdos243/Tails.lean) | `Hypotheses`, `Conjecture`, `summable_reciprocals`, `tail_limit`, `exists_orbit` |
| [Crossings](Erdos243/Crossings.lean) | `common_persists`, `eventually_coprime`, `Orbit.sylvester_of_bounded_rises` |
| [Reduced](Erdos243/Reduced.lean) | `reduced_step`, `coprime_next`, `reduced_escapes`, `square_dvd_of_loss` |
| [Records](Erdos243/Records.lean) | `excess`, `periodic_bound`, `one_prime_bound`, `two_prime_bound` |
| [SmallPrime](Erdos243/SmallPrime.lean) | `potential_step`, `large_factors` |
| [Two](Erdos243/Two.lean) | `sylvester_of_record_excess`, `sylvester_of_record_twos`, `reduced_tail`, `sylvester_iff_record_excess` |
| [Observable](Erdos243/Observable.lean) | `scale`, `BoundedRises`, `sylvester_iff_bounded_rises`, `conjecture_iff_bounded_rises` |
| [Residues](Erdos243/Residues.lean) | `LinearResidue`, `residue_determinant`, `sylvester_of_bounded_residue` |
| [Intervals](Erdos243/Intervals.lean) | `QuadOn`, `endpoint_dvd`, `endpoint_exact`, `eventually_square_block`, `common_bound_of_discriminants` |
| [Inverse](Erdos243/Inverse.lean) | `inverse_column`, `affine_step`, `slope_rational`, `slope_denominator`, `slope_divides`, `last_jump`, `affine_constant` |
| [OrbitConverse](Erdos243/OrbitConverse.lean) | `quadratic_growth`, `sum_from_orbit`, `hypotheses_shift`, `conjecture_iff_orbits` |
| [Realization](Erdos243/Realization.lean) | `Compatible`, `fixed_start_iff`, `realize_repeated`, `compatible_iff`, `columns_iff` |
| [Degree](Erdos243/Degree.lean) | `eisenstein_degree`, `full_degree`, `degree_of_differences` |
| [LocalColumn](Erdos243/LocalColumn.lean) | `last_column_real`, `every_modulus`, `modular_without_rational` |
| [Egyptian](Erdos243/Egyptian.lean) | `avoiding_greedy`, `avoiding_fraction`, `harmonic_prefix`, `fill_below` |
| [Normalization](Erdos243/Normalization.lean) | `prescribe`, `sum_one_iff`, `prescribe_prefix`, `prefix_iff`, `flat_iff`, `unit_residues_iff` |
| [Backward](Erdos243/Backward.lean) | `critical_cases`, `second_identity`, `unique_pair`, `backward_affine`, `power_denominator` |
| [Separation](Erdos243/Separation.lean) | `Match.slope_one`, `equal_tails_of_matches`, `clean_pair`, `window` |
| [Weighted](Erdos243/Weighted.lean) | `WeightBound`, `HasCompanion`, `weighted_summable_norm`, `weighted_remainder_bound` |
| [Companion](Erdos243/Companion.lean) | `sylvester_of_companion`, `sylvester_weight_rational`, `sylvester_iff_hasCompanion` |
| [Rank](Erdos243/Rank.lean) | `TailIndependent`, `Minor.first_lower`, `residue_rank_bound`, `residue_independent` |
| [RankWeights](Erdos243/RankWeights.lean) | `SlopeBounds`, `weight_rank_bound`, `scale_escapes`, `sylvester_of_weight_rank` |
| [RankConverse](Erdos243/RankConverse.lean) | `HasRank`, `pulse_independent`, `telescoping_rational`, `sylvester_iff_hasRank` |
| [Brackets](Erdos243/Brackets.lean) | `eventually_proportional`, `sylvester_of_bounded_cross_products` |
| [Slopes](Erdos243/Slopes.lean) | `SlowSlopes`, `scale_decay`, `slopes_summable_norm` |
| [SlowVariation](Erdos243/SlowVariation.lean) | `slope_approximation`, `sylvester_of_slow_slopes` |
| [Rigidity](Erdos243/Rigidity.lean) | `rounded_slow`, `rational_iff_exact_weights` |
| [FloorWeights](Erdos243/FloorWeights.lean) | `floor_sum_rational_iff`, `half_sum_rational_iff` |
| [Powers](Erdos243/Powers.lean) | `numerator_decay`, `exact_powers`, `finite_support_of_power_gap` |
| [Ceiling](Erdos243/Ceiling.lean) | `ceilingWeight`, `ceiling_summable`, `ceiling_rational_iff` |
| [Partitions](Erdos243/Partitions.lean) | `ceilingPart_none`, `ceilingPart_some`, `ceiling_partition_independent` |
| [Catalogue](Erdos243/Catalogue.lean) | `hasSum_rat_iff`, `catalogue_iff_conjecture`, `integer_iff_conjecture`, `catalogue_iff_bounded_rises`, `catalogue_iff_companion` |

The [library entry point](Erdos243.lean) imports the proofs and contains `catalogue_iff_half_sum`, `catalogue_iff_rank` and `catalogue_iff_record_excess`. [CheckAxioms.lean](CheckAxioms.lean) lists the declarations audited. All currently listed results depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Which formulation? / ¿Qué versión del problema?

[Catalogue.lean](Erdos243/Catalogue.lean) proves that the following propositions are equivalent.

* `Conjecture` uses positive natural numbers and the condition that the real sum is rational.
* `CatalogueStatement` uses the index, natural subtraction and rational summability conventions of [Formal Conjectures, #243](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/243.lean). A possible initial zero is dropped. Lean defines the reciprocal of zero to be zero.
* `IntegerStatement` allows signed, nonzero integers. Every strictly increasing sequence of integers is eventually positive.

La demostración usa la inclusión topológica de los racionales en los reales, la estabilidad de la suma ante la supresión de un prefijo finito y el hecho de que la recurrencia solo se exige desde algún índice. El proyecto enuncia las tres versiones localmente. No importa ni presupone el teorema abierto de la base externa.

[Normalization](../normalization.md) further reduces the conjecture to any prescribed positive rational total and admissible finite prefix. The equivalent integral formulation has both initial coordinates equal to one. [Explicación en español](../normalization.es.md).

The [separation argument](../notes/erdos-243-separacion.md) uses an external bound for integral points on hyperelliptic curves. Lean proves the algebra behind the two quartics and the finite propagation argument once a sequence of affine relations is given. The asymptotic separation result is a paper proof.

## Additional checks / Verificadores adicionales

On Linux with bubblewrap and user namespaces enabled, `lake check --paranoid` checks the default targets in a sandbox. The [saved report](../checks/lean-report.json) has a narrower scope. It records a local check on macOS of a selected export created after `./verify.sh`, with sandboxing unavailable. Dependency resolution and compilation are marked as skipped in that report. They ran separately. The [digest](../checks/export.sha256) identifies that particular export. The large export itself is excluded.

Para preparar la exportación de los teoremas seleccionados, ejecuta desde esta carpeta los siguientes comandos. El segundo requiere Linux con `bwrap`. El informe local de macOS se obtuvo con el aislamiento desactivado sobre una exportación propia. No ejecutes código de terceros sin revisarlo.

```sh
lake env leanexport Erdos243 -- $(awk '/^#print axioms/ {print $3}' CheckAxioms.lean) > .lake/build/results.ndjson
lake check --paranoid --json --from-export=.lake/build/results.ndjson
```
