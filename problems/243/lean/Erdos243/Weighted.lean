module

public import Erdos243.Observable
public import Erdos243.Residues

/-!
# Weighted sums of reciprocal tails

The term at n is b(n) times the reciprocal tail starting at n+1.
Integer weights of size O(a(n)^2 / P(n)) are allowed, where P(n) is the
product of the first n terms. Absolute convergence follows from the hypotheses.
-/

@[expose] public section

open Filter Topology
noncomputable section

namespace Erdos243

def WeightBound (a : ℕ → ℕ) (b : ℕ → ℤ) : Prop :=
  ∃ K : ℕ, ∀ᶠ n in atTop, (denominator a 1 n : ℤ) * |b n| ≤ K * (a n : ℤ)^2

def weighted (a : ℕ → ℕ) (b : ℕ → ℤ) (n : ℕ) : ℝ :=
  (b n : ℝ) * tail a (n+1)

def weightedTail (a : ℕ → ℕ) (b : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑' i, weighted a b (i+n)

def HasCompanion (a : ℕ → ℕ) : Prop :=
  ∃ b : ℕ → ℤ, WeightBound a b ∧ (∃ᶠ n in atTop, b n ≠ 0) ∧
    ∃ r : ℚ, (∑' i, weighted a b i) = (r : ℝ)

namespace Hypotheses
variable {a : ℕ → ℕ} (h : Hypotheses a) {b : ℕ → ℤ}

include h

theorem product_growth : ∀ᶠ n in atTop, ∀ j : ℕ,
    (denominator a 1 n : ℝ) ≤ (denominator a 1 (j+n) : ℝ) * ((1:ℝ)/2)^j := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp h.increasing.tendsto_atTop 2)
  refine eventually_atTop.mpr ⟨N, fun n hn j => ?_⟩
  induction j with
  | zero => simp
  | succ k ih =>
    rw [show k.succ+n = k+n+1 by omega, denominator_succ, Nat.cast_mul, pow_succ]
    have ha : (2 : ℝ) ≤ a (k+n) := by exact_mod_cast hN (k+n) (by omega)
    apply le_trans ih
    have hm := mul_le_mul_of_nonneg_right ha (show 0 ≤
      (denominator a 1 (k+n) : ℝ) * ((1:ℝ)/2)^k by positivity)
    linarith

theorem weighted_bound (hb : WeightBound a b) :
    ∃ B : ℕ, ∀ᶠ n in atTop, (denominator a 1 n : ℝ) * ‖weighted a b n‖ ≤ B := by
  obtain ⟨K, hK⟩ := hb
  refine ⟨4*K, ?_⟩
  filter_upwards [hK, (tendsto_add_atTop_nat 1).eventually h.tail_upper,
    h.ratio.eventually_const_le (show (1:ℝ)/2 < 1 by norm_num)] with n hn ht hr
  have ha := h.pos_real n
  have ha' := h.pos_real (n+1)
  have he := (le_div_iff₀ (pow_pos ha 2)).mp hr
  have hK' : (denominator a 1 n : ℝ) * |(b n : ℝ)| ≤ (K : ℝ) * (a n : ℝ)^2 := by
    exact_mod_cast hn
  change tail a (n+1) ≤ (a (n+1) : ℝ)⁻¹ * 2 at ht
  rw [Real.norm_eq_abs, weighted, abs_mul, abs_of_pos (h.tail_pos _), ← mul_assoc]
  apply le_trans (mul_le_mul hK' ht (h.tail_pos _).le (by positivity))
  push_cast
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ K by positivity)]

theorem weighted_geometric (hb : WeightBound a b) :
    ∃ B : ℕ, ∀ᶠ n in atTop, ∀ j : ℕ,
      (denominator a 1 n : ℝ) * ‖weighted a b (j+n)‖ ≤ (B : ℝ) * ((1:ℝ)/2)^j := by
  obtain ⟨B,hB⟩ := h.weighted_bound hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp hB
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop N, h.product_growth] with n hn hp j
  apply le_trans (mul_le_mul_of_nonneg_right (hp j) (norm_nonneg _))
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hN (j+n) (by omega)) (by positivity)

theorem weighted_summable_norm (hb : WeightBound a b) :
    Summable (fun n => ‖weighted a b n‖) := by
  obtain ⟨B,hB⟩ := h.weighted_geometric hb
  obtain ⟨n, hn⟩ := hB.exists
  have hd : (0 : ℝ) < denominator a 1 n := by exact_mod_cast h.denominator_pos 1 one_pos n
  apply (summable_nat_add_iff n).mp
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    ((hg.mul_left (B : ℝ)).mul_left (denominator a 1 n : ℝ)⁻¹)
  intro j
  rw [le_inv_mul_iff₀ hd]
  exact hn j

theorem weighted_summable (hb : WeightBound a b) : Summable (weighted a b) :=
  (h.weighted_summable_norm hb).of_norm

theorem weighted_remainder_bound (hb : WeightBound a b) :
    ∃ B : ℕ, ∀ᶠ n in atTop, (denominator a 1 n : ℝ) * |weightedTail a b n| ≤ B := by
  obtain ⟨B,hB⟩ := h.weighted_geometric hb
  refine ⟨B*2, ?_⟩
  filter_upwards [hB] with n hn
  have hs := (summable_nat_add_iff n).mpr (h.weighted_summable_norm hb)
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have ht := (hs.mul_left (denominator a 1 n : ℝ)).tsum_le_tsum hn (hg.mul_left (B : ℝ))
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at ht
  rw [weightedTail, ← Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (by positivity))
  norm_num at ht ⊢
  exact ht

end Hypotheses

theorem weighted_tail_step {a : ℕ → ℕ} {b : ℕ → ℤ}
    (hb : Summable (weighted a b)) (n : ℕ) :
    weightedTail a b n = weighted a b n + weightedTail a b (n+1) := by
  have hs := (summable_nat_add_iff n).mpr hb
  simpa only [weightedTail, zero_add, add_assoc, add_comm 1 n] using hs.tsum_eq_zero_add

end Erdos243
