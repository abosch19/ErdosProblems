module

public import Erdos243.Companion
public import Mathlib.Topology.Instances.Rat

/-!
# Comparing formulations of Erdős 243

The natural-number formulation in google-deepmind/formal-conjectures uses
an index n-1, natural subtraction, and summability in the rationals. A
strictly increasing sequence of naturals may start at zero. Dropping its
first term handles that convention and keeps the remaining terms positive.

Reference: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/243.lean
-/

@[expose] public section

open Filter Topology

namespace Erdos243

/-- The assertion with the index and type conventions of Formal Conjectures. -/
def CatalogueStatement : Prop := ∀ a : ℕ → ℕ, StrictMono a →
    Tendsto (fun n => (a n : ℝ) / a (n-1) ^ 2) atTop (𝓝 1) →
    Summable (fun n => (1 : ℚ) / a n) →
    ∀ᶠ n in atTop, a n = a (n-1) ^ 2 - a (n-1) + 1

variable {a : ℕ → ℕ}

/-- A rational sum means convergence to that rational in the real embedding. -/
theorem hasSum_rat_iff (a : ℕ → ℕ) (r : ℚ) :
    HasSum (fun n => (1 : ℚ) / a n) r ↔
      HasSum (fun n => (a n : ℝ)⁻¹) (r : ℝ) := by
  unfold HasSum
  rw [Rat.isEmbedding_coe_real.tendsto_nhds_iff]
  simp only [Function.comp_def, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

theorem Hypotheses.summable_rat (h : Hypotheses a) :
    Summable (fun i => (1 : ℚ) / a i) := by
  obtain ⟨r, hr⟩ := h.rational
  refine ⟨r, (hasSum_rat_iff a r).mpr ?_⟩
  rw [← hr]
  exact h.summable_reciprocals.hasSum

theorem catalogue_limit_iff (a : ℕ → ℕ) :
    Tendsto (fun n => (a n : ℝ) / a (n-1)^2) atTop (𝓝 1) ↔
    Tendsto (fun n => (a (n+1) : ℝ) / (a n : ℝ)^2) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [Nat.add_sub_cancel]

theorem catalogue_step_iff (a : ℕ → ℕ) (n : ℕ) :
    a (n+1) = a n ^ 2 - a n + 1 ↔ a (n+1) + a n = a n ^ 2 + 1 := by
  have hh := Nat.le_self_pow (show (2 : ℕ) ≠ 0 by decide) (a n)
  omega

theorem catalogue_conclusion_iff (a : ℕ → ℕ) :
    (∀ᶠ n in atTop, a n = a (n-1)^2 - a (n-1) + 1) ↔ Sylvester a := by
  constructor
  · intro hs
    obtain ⟨N,hN⟩ := eventually_atTop.mp hs
    exact ⟨N, fun n hn => (catalogue_step_iff a n).mp (by simpa using hN (n+1) (by omega))⟩
  · rintro ⟨N,hN⟩
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    have hh := (catalogue_step_iff a (n-1)).mpr (hN (n-1) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh

theorem sylvester_shift_iff (a : ℕ → ℕ) :
    Sylvester (fun n => a (n+1)) ↔ Sylvester a := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N+1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact hN k (by omega)
  · rintro ⟨N,hN⟩
    exact ⟨N, fun n hn => hN (n+1) (by omega)⟩

theorem hypotheses_of_catalogue (ha : StrictMono a)
    (ht : Tendsto (fun n => (a n : ℝ) / a (n-1)^2) atTop (𝓝 1))
    (hr : Summable (fun n => (1 : ℚ) / a n)) :
    Hypotheses (fun n => a (n+1)) := by
  obtain ⟨r, hsum⟩ := (summable_nat_add_iff 1).mpr hr
  refine ⟨fun n => lt_of_le_of_lt (Nat.zero_le (a n)) (ha (Nat.lt_succ_self _)),
    fun _ _ h => ha (Nat.add_lt_add_right h _), ?_, r, ?_⟩
  · exact (tendsto_add_atTop_iff_nat 1).mpr ((catalogue_limit_iff a).mp ht)
  · exact ((hasSum_rat_iff (fun n => a (n+1)) r).mp hsum).tsum_eq

/-- The two formulations agree, including the possible initial zero. -/
theorem catalogue_iff_conjecture : CatalogueStatement ↔ Conjecture := by
  constructor
  · intro H a h
    exact (catalogue_conclusion_iff a).mp (H a h.increasing
      ((catalogue_limit_iff a).mpr h.ratio) h.summable_rat)
  · intro H a ha ht hr
    exact (catalogue_conclusion_iff a).mpr ((sylvester_shift_iff a).mp
      (H _ (hypotheses_of_catalogue ha ht hr)))

theorem catalogue_iff_bounded_rises : CatalogueStatement ↔
    ∀ a : ℕ → ℕ, Hypotheses a → BoundedRises a :=
  catalogue_iff_conjecture.trans conjecture_iff_bounded_rises

theorem catalogue_iff_companion : CatalogueStatement ↔
    ∀ a : ℕ → ℕ, Hypotheses a → HasCompanion a := by
  rw [catalogue_iff_conjecture]
  exact ⟨fun H a h => (sylvester_iff_hasCompanion h).mp (H a h),
    fun H a h => (sylvester_iff_hasCompanion h).mpr (H a h)⟩

/-- Literal signed integers with defined reciprocals. A finite negative prefix is allowed. -/
def IntegerStatement : Prop := ∀ a : ℕ → ℤ, StrictMono a → (∀ n, a n ≠ 0) →
    Tendsto (fun n => (a (n+1) : ℝ) / (a n : ℝ)^2) atTop (𝓝 1) →
    Summable (fun n => (1 : ℚ) / a n) →
    ∀ᶠ n in atTop, a (n+1) = a n ^ 2 - a n + 1

/-- Removing a finite prefix also covers strictly increasing signed sequences. -/
theorem integer_iff_conjecture : IntegerStatement ↔ Conjecture := by
  constructor
  · intro H a h
    let u (n : ℕ) : ℤ := a n
    have hu : StrictMono u := by
      intro i j hij
      unfold u
      exact_mod_cast h.increasing hij
    have hne (i : ℕ) : u i ≠ 0 := by
      unfold u
      exact_mod_cast (h.pos i).ne'
    have ht : Tendsto (fun n => (u (n+1) : ℝ) / (u n : ℝ)^2) atTop (𝓝 1) := by
      simpa only [u, Int.cast_natCast] using h.ratio
    have hr : Summable (fun n => (1 : ℚ) / u n) := by
      simpa only [u, Int.cast_natCast] using h.summable_rat
    obtain ⟨N,hN⟩ := eventually_atTop.mp (H u hu hne ht hr)
    refine ⟨N, fun i hi => ?_⟩
    have he : u (i+1) + u i = u i ^ 2 + 1 := by linarith [hN i hi]
    unfold u at he
    exact_mod_cast he
  · intro H a ha _ ht hr
    let m := (a 0).natAbs + 1
    have hinc (n : ℕ) : a 0 + n ≤ a n := by
      induction n with
      | zero => simp
      | succ k ih =>
        have hh : a k < a (k+1) := ha (Nat.lt_succ_self k)
        omega
    have hpos (n : ℕ) : 0 < a (n+m) := by
      have hh := hinc (n+m)
      unfold m at *
      omega
    let b (n : ℕ) := (a (n+m)).toNat
    have hb (n : ℕ) : (b n : ℤ) = a (n+m) := Int.toNat_of_nonneg (hpos n).le
    have bp (n : ℕ) : 0 < b n := by
      have hh := hb n
      have hp := hpos n
      omega
    have bm : StrictMono b := by
      intro i j hij
      have hh := ha (Nat.add_lt_add_right hij m)
      rw [← hb, ← hb] at hh
      exact_mod_cast hh
    have bt : Tendsto (fun n => (b (n+1) : ℝ) / (b n : ℝ)^2) atTop (𝓝 1) := by
      apply ((tendsto_add_atTop_iff_nat m).mpr ht).congr'
      refine Eventually.of_forall fun i => ?_
      dsimp
      rw [show i+m+1 = i+1+m by omega, ← hb, ← hb, Int.cast_natCast, Int.cast_natCast]
    obtain ⟨r, hr'⟩ := (summable_nat_add_iff m).mpr hr
    have br : HasSum (fun n => (1 : ℚ) / b n) r := by
      simpa only [← hb, Int.cast_natCast] using hr'
    obtain ⟨N, hN⟩ := H b ⟨bp, bm, bt, r, ((hasSum_rat_iff b r).mp br).tsum_eq⟩
    filter_upwards [eventually_ge_atTop (N+m)] with n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show m ≤ n by omega)
    have he : (b (i+1) : ℤ) + b i = (b i : ℤ)^2 + 1 := by
      exact_mod_cast hN i (by omega)
    rw [hb, hb] at he
    rw [show i+m+1 = i+1+m by omega]
    linarith

end Erdos243
