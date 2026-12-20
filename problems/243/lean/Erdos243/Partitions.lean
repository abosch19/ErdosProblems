module

public import Erdos243.Ceiling
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Linear independence of all the parts of a ceiling-weighted sum

The partition may be infinite. Each part must contain infinitely many
indices. We include 1 in the family by using the extra index none.
-/

@[expose] public section

open Filter Topology
noncomputable section

namespace Erdos243

variable {a : ℕ → ℕ} {ι : Type*}

theorem clear_denominators (s : Finset ι) (g : ι → ℚ) :
    ∃ (d : ι → ℤ) (M : ℕ), 0 < M ∧ ∀ i ∈ s, (d i : ℝ) = M * (g i : ℝ) := by
  classical
  let M := ∏ i ∈ s, (g i).den
  have hp : 0 < M := Finset.prod_pos fun i _ => (g i).den_pos
  refine ⟨fun i => ((M / (g i).den : ℕ) : ℤ) * (g i).num, M, hp, ?_⟩
  intro i hi
  have hd : (g i).den ∣ M := Finset.dvd_prod_of_mem (fun j => (g j).den) hi
  have hh : ((M / (g i).den : ℕ) : ℝ) * (g i).den = M := by
    exact_mod_cast Nat.div_mul_cancel hd
  rw [Int.cast_mul, Int.cast_natCast]
  have he : (g i : ℝ) * (g i).den = (g i).num := by exact_mod_cast (g i).mul_den_eq_num
  rw [← he]
  linear_combination (g i : ℝ) * hh

theorem independent_of_integer_relations {v : ι → ℝ}
    (hi : ∀ (s : Finset ι) (d : ι → ℤ), (∑ i ∈ s, (d i : ℝ) * v i) = 0 →
      ∀ i ∈ s, d i = 0) : LinearIndependent ℚ v := by
  rw [linearIndependent_iff']
  intro s g he i hi'
  obtain ⟨d,M,hp,hd⟩ := clear_denominators s g
  have hz : (∑ j ∈ s, (d j : ℝ) * v j) = 0 := by
    rw [← mul_zero (M : ℝ), ← he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hd j hj, Rat.smul_def, mul_assoc]
  have hh := hd i hi'
  rw [hi s d hz i hi', Int.cast_zero] at hh
  have hp' : (M : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  exact_mod_cast (mul_eq_zero.mp hh.symm).resolve_left hp'

variable [DecidableEq ι]

def classIndicator (p : ℕ → ι) (i : Option ι) (n : ℕ) : ℤ :=
  if some (p n) = i then 1 else 0

def ceilingPart (a : ℕ → ℕ) (γ : ℝ) (p : ℕ → ι) (i : Option ι) : ℝ :=
  (if i = none then 1 else 0) + ∑' n, ceilingSeries a γ (classIndicator p i) n

@[simp] theorem ceilingPart_none (a : ℕ → ℕ) (γ : ℝ) (p : ℕ → ι) :
    ceilingPart a γ p none = 1 := by
  simp [ceilingPart, ceilingSeries, classIndicator, weighted]

theorem ceilingPart_some (a : ℕ → ℕ) (γ : ℝ) (p : ℕ → ι) (j : ι) :
    ceilingPart a γ p (some j) = ∑' n,
      if p n = j then (ceilingWeight a γ n : ℝ) * tail a (n+1) else 0 := by
  simp only [ceilingPart, Option.some_ne_none, ite_false, zero_add]
  apply tsum_congr
  intro n
  by_cases hn : p n = j <;> simp [ceilingSeries, classIndicator, weighted, hn]

namespace Hypotheses
variable (h : Hypotheses a)
include h

theorem ceiling_combination {γ : ℝ} (hγ : 0 < γ) (p : ℕ → ι)
    (s : Finset (Option ι)) (d : Option ι → ℤ) :
    (∑ i ∈ s, (d i : ℝ) * ceilingPart a γ p i) =
      (if none ∈ s then (d none : ℝ) else 0) +
      ∑' n, ceilingSeries a γ (fun k => if some (p k) ∈ s then d (some (p k)) else 0) n := by
  let G := fun i n => (d i : ℝ) * ceilingSeries a γ (classIndicator p i) n
  have hg (i : Option ι) (_ : i ∈ s) : Summable (G i) := by
    have hu : ∀ᶠ n in atTop, |(classIndicator p i n : ℝ)| ≤ 1 := by
      refine Eventually.of_forall fun n => ?_
      unfold classIndicator
      split <;> norm_num
    exact (h.ceiling_summable hγ zero_le_one hu).of_norm.mul_left _
  have he (n : ℕ) : (∑ i ∈ s, G i n) =
      ceilingSeries a γ (fun k => if some (p k) ∈ s then d (some (p k)) else 0) n := by
    have hi (i : Option ι) : G i n =
        if some (p n) = i then
          (d i : ℝ) * ((ceilingWeight a γ n : ℝ) * tail a (n+1)) else 0 := by
      by_cases hh : some (p n) = i <;> simp [G,ceilingSeries,weighted,classIndicator,hh]
    simp_rw [hi]
    rw [Finset.sum_ite_eq]
    split <;> simp [ceilingSeries, weighted, *, mul_assoc]
  simp only [ceilingPart, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  congr 1
  simp_rw [← tsum_mul_left]
  exact (Summable.tsum_finsetSum hg).symm.trans (tsum_congr he)

/-- All part sums, together with the constant 1, are linearly independent
over the rationals. No restriction on the lengths of gaps is needed. -/
theorem ceiling_partition_independent {k t : ℕ} (hk : 0 < k) (ht : 0 < t)
    {p : ℕ → ι} (hp : ∀ j, ∃ᶠ n in atTop, p n = j) :
    LinearIndependent ℚ (ceilingPart a ((k:ℝ)/t) p) := by
  apply independent_of_integer_relations
  intro s d he
  let c := fun n => if some (p n) ∈ s then d (some (p n)) else 0
  let K := ∑ i ∈ s, |(d i : ℝ)|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb : ∀ᶠ n in atTop, |(c n : ℝ)| ≤ K := by
    refine Eventually.of_forall fun n => ?_
    unfold c
    split
    · exact Finset.single_le_sum (f := fun i => |(d i : ℝ)|) (fun _ _ => abs_nonneg _)
        (by assumption)
    · simpa using hK
  have hh := he
  rw [h.ceiling_combination (by positivity) p s d] at hh
  have hz : ∀ᶠ n in atTop, c n = 0 := by
    apply (h.ceiling_rational_iff hk ht hK hb).mp
    refine ⟨-(if none ∈ s then (d none : ℚ) else 0), ?_⟩
    rw [Rat.cast_neg, apply_ite (fun x : ℚ => (x : ℝ)), Rat.cast_intCast, Rat.cast_zero]
    exact eq_neg_of_add_eq_zero_right hh
  have hs (j : ι) (hj : some j ∈ s) : d (some j) = 0 := by
    obtain ⟨n,hn,he'⟩ := ((hp j).and_eventually hz).exists
    simpa [c,hn,hj] using he'
  intro i hi
  cases i with
  | some j => exact hs j hi
  | none =>
    rw [Finset.sum_eq_single none] at he
    · simpa using he
    · rintro (_|j) hj hne
      · contradiction
      · simp [hs j hj]
    · exact fun hn => False.elim (hn hi)

end Hypotheses
end Erdos243
