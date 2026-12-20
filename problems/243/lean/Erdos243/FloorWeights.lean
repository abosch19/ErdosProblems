module

public import Erdos243.Rigidity

/-!
# Floor weights

For a fixed nonzero real alpha, sum floor(alpha a(n)) times the next tail.
The sum is rational exactly for recurrent sequences and rational alpha
strictly between zero and one whose denominator divides a(n)-1 eventually.
The choice alpha = 1/2 is a single explicit test.
-/

@[expose] public section

open Filter Topology
noncomputable section

namespace Erdos243

variable {a : ℕ → ℕ} {α : ℝ}

def floorWeights (a : ℕ → ℕ) (α : ℝ) (n : ℕ) : ℤ := ⌊α * a n⌋

def floorSum (a : ℕ → ℕ) (α : ℝ) : ℝ := ∑' i, weighted a (floorWeights a α) i

theorem integer_multiple_iff (r : ℚ) (m : ℕ) :
    (∃ z : ℤ, (z : ℝ) = (r : ℝ) * m) ↔ r.den ∣ m := by
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  constructor
  · rintro ⟨z,hz⟩
    rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hp.ne'] at hz
    have he : z * (r.den : ℤ) = r.num * (m : ℤ) := by exact_mod_cast hz
    have hd : (r.den : ℤ) ∣ r.num * (m : ℤ) := by rw [← he]; exact dvd_mul_left _ _
    have hd' := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hd'
    exact r.reduced.symm.dvd_of_dvd_mul_left hd'
  · rintro ⟨k, rfl⟩
    refine ⟨r.num * k, ?_⟩
    rw [Rat.cast_def]
    push_cast
    field_simp

namespace Hypotheses
variable (h : Hypotheses a)
include h

theorem floor_slopes (α : ℝ) :
    SlowSlopes a (floorWeights a α) ∧ Tendsto (slope a (floorWeights a α)) atTop (𝓝 α) := by
  apply h.rounded_slow (M := 1) zero_le_one
  refine Eventually.of_forall fun n => ?_
  unfold floorWeights
  have h1 := Int.floor_le (α * a n)
  have h2 := Int.lt_floor_add_one (α * a n)
  have hp : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  rw [abs_le]
  constructor <;> linarith

theorem floor_summable (α : ℝ) : Summable (weighted a (floorWeights a α)) :=
  (h.slopes_summable_norm (h.floor_slopes α).1).of_norm

theorem floor_support (hne : α ≠ 0) : ∃ᶠ n in atTop, floorWeights a α n ≠ 0 := by
  by_contra hf
  have hz : ∀ᶠ n in atTop, floorWeights a α n = 0 := by
    simpa only [not_frequently, not_not] using hf
  have he : ∀ᶠ n in atTop, slope a (floorWeights a α) n = 0 := by
    filter_upwards [hz] with n hn
    simp [slope, hn]
  exact hne (tendsto_nhds_unique (h.floor_slopes α).2 (EventuallyEq.tendsto he))

theorem floor_exact_iff (hne : α ≠ 0) :
    (∀ᶠ n in atTop, (floorWeights a α n : ℝ) = α * ((a n : ℝ) - 1)) ↔
      0 < α ∧ α < 1 ∧ ∃ r : ℚ, α = (r : ℝ) ∧ ∀ᶠ n in atTop, r.den ∣ a n - 1 := by
  constructor
  · intro he
    obtain ⟨j,hj,hj'⟩ := (he.and (tendsto_atTop.mp h.increasing.tendsto_atTop 2)).exists
    let r := (floorWeights a α j : ℚ) / ((a j : ℚ) - 1)
    have heq : α = (r : ℝ) := by
      have h2 : (2 : ℝ) ≤ a j := by exact_mod_cast hj'
      unfold r
      push_cast
      exact (eq_div_iff (by linarith : (a j : ℝ) - 1 ≠ 0)).mpr hj.symm
    have h1 : (floorWeights a α j : ℝ) ≤ α * a j := Int.floor_le _
    have h2 : α * a j < (floorWeights a α j : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨lt_of_le_of_ne (by linarith) hne.symm, by linarith, r, heq, ?_⟩
    filter_upwards [he] with n hn
    apply (integer_multiple_iff r (a n - 1)).mp
    refine ⟨floorWeights a α n, ?_⟩
    rwa [Nat.cast_sub (h.pos n), Nat.cast_one, ← heq]
  · rintro ⟨hp,hl,r,heq,hd⟩
    filter_upwards [hd] with n hn
    obtain ⟨z,hz⟩ := (integer_multiple_iff r (a n - 1)).mpr hn
    rw [Nat.cast_sub (h.pos n), Nat.cast_one, ← heq] at hz
    have he : floorWeights a α n = z := by
      apply Int.floor_eq_iff.mpr
      constructor <;> linarith
    rw [he, hz]

/-- Classification for every nonzero real parameter. -/
theorem floor_sum_rational_iff (hne : α ≠ 0) :
    (∃ r : ℚ, floorSum a α = (r : ℝ)) ↔
      Sylvester a ∧ 0 < α ∧ α < 1 ∧
        ∃ r : ℚ, α = (r : ℝ) ∧ ∀ᶠ n in atTop, r.den ∣ a n - 1 := by
  obtain ⟨hb,ht⟩ := h.floor_slopes α
  unfold floorSum
  rw [h.rational_iff_exact_weights hb ht (h.floor_support hne), h.floor_exact_iff hne]

theorem sylvester_even_pred (hs : Sylvester a) : ∀ᶠ n in atTop, 2 ∣ a n - 1 := by
  obtain ⟨N,hN⟩ := hs
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have he : a (k+1) - 1 = a k * (a k - 1) := by
    rw [Nat.mul_sub, mul_one, ← sq]
    have hh := hN k (by omega)
    have hp := h.pos (k+1)
    omega
  rw [show k.succ = k+1 by rfl, he]
  exact even_iff_two_dvd.mp (Nat.even_mul_pred_self (a k))

/-- The extra arithmetic condition is automatic at alpha = 1/2. -/
theorem half_sum_rational_iff :
    (∃ r : ℚ, floorSum a (1/2) = (r : ℝ)) ↔ Sylvester a := by
  rw [h.floor_sum_rational_iff (by norm_num : (1:ℝ)/2 ≠ 0)]
  refine ⟨fun h' => h'.1, fun hs => ⟨hs, by norm_num, by norm_num, (1:ℚ)/2,
    by norm_num, ?_⟩⟩
  filter_upwards [h.sylvester_even_pred hs] with n hn
  apply (integer_multiple_iff ((1:ℚ)/2) (a n - 1)).mp
  obtain ⟨k,hk⟩ := hn
  refine ⟨k, ?_⟩
  rw [hk]
  push_cast
  ring

end Hypotheses
end Erdos243
