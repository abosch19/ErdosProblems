module

public import Erdos243.Catalogue
public import Erdos243.FloorWeights
public import Erdos243.Two
public import Erdos243.RankConverse
public import Erdos243.Partitions
public import Erdos243.Intervals
public import Erdos243.Inverse
public import Erdos243.Degree
public import Erdos243.LocalColumn
public import Erdos243.Realization
public import Erdos243.Normalization
public import Erdos243.Separation

/-!
Theorems about positive reciprocal sums in Erdős problem 243.
Entry points include `Erdos243.sylvester_iff_bounded_rises`,
`Erdos243.sylvester_iff_hasCompanion`,
`Erdos243.Hypotheses.sylvester_iff_hasRank`,
`Erdos243.Hypotheses.ceiling_partition_independent`,
`Erdos243.Hypotheses.sylvester_iff_record_excess` and
`Erdos243.Hypotheses.floor_sum_rational_iff`.
-/

open Filter

namespace Erdos243

/-- An explicit second sum whose rationality would suffice for the catalogue question. -/
public theorem catalogue_iff_half_sum :
    CatalogueStatement ↔ ∀ a : ℕ → ℕ, Hypotheses a →
      ∃ r : ℚ, floorSum a (1/2) = (r : ℝ) := by
  rw [catalogue_iff_conjecture]
  exact ⟨fun H a h => h.half_sum_rational_iff.mpr (H a h),
    fun H a h => h.half_sum_rational_iff.mp (H a h)⟩

/-- A reduced-numerator criterion equivalent to the full catalogue statement.
Only the existence of the bound remains a hypothesis on the right. -/
public theorem catalogue_iff_record_excess :
    CatalogueStatement ↔ ∀ (a : ℕ → ℕ) (h : Hypotheses a),
      ∃ L : ℕ, ∀ᶠ n in atTop,
        h.tailOrbit.excess 2 n ^ 2 ≤ L * h.tailOrbit.record n := by
  rw [catalogue_iff_conjecture]
  exact ⟨fun H a h => h.sylvester_iff_record_excess.mp (H a h),
    fun H a h => h.sylvester_iff_record_excess.mpr (H a h)⟩

/-- The number of simultaneous independent families can be fixed in advance. -/
public theorem catalogue_iff_rank {r : ℕ} (hr : 0 < r) :
    CatalogueStatement ↔ ∀ a : ℕ → ℕ, Hypotheses a → HasRank a r := by
  rw [catalogue_iff_conjecture]
  exact ⟨fun H a h => (h.sylvester_iff_hasRank hr).mp (H a h),
    fun H a h => (h.sylvester_iff_hasRank hr).mpr (H a h)⟩

end Erdos243
