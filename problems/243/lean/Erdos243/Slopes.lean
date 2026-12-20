module

public import Erdos243.Companion

/-!
# Slowly varying normalized weights

The normalization is beta(n) = b(n)/a(n). We allow unbounded beta:
a bound on W(n)^2 times the absolute first difference already supplies
the estimates needed for absolute convergence.
-/

@[expose] public section

open Filter Topology
noncomputable section

namespace Erdos243

variable {a : ℕ → ℕ} {b : ℕ → ℤ}

def slope (a : ℕ → ℕ) (b : ℕ → ℤ) (n : ℕ) : ℝ := (b n : ℝ) / a n

def SlowSlopes (a : ℕ → ℕ) (b : ℕ → ℤ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
    scale a n ^ 2 * |slope a b (n+1) - slope a b n| ≤ K

theorem Orbit.eventually_double (s : Orbit a) :
    ∀ᶠ n in atTop, (s.C (n+1) : ℝ) ≤ 2 * s.C n := by
  filter_upwards [s.small 1] with n hn
  rw [Nat.cast_one, one_mul, abs_lt] at hn
  exact_mod_cast (show s.C (n+1) ≤ 2 * s.C n by omega)

namespace Hypotheses
variable (h : Hypotheses a)
include h

theorem eventually_eight : ∀ᶠ n in atTop, 8 * (a n : ℝ) ≤ a (n+1) := by
  filter_upwards [h.ratio.eventually_const_le (show (1:ℝ)/2 < 1 by norm_num),
    tendsto_atTop.mp h.tends_to_infinity 16] with n hn h16
  have he := (le_div_iff₀ (pow_pos (h.pos_real n) 2)).mp hn
  nlinarith

theorem scale_double : ∀ᶠ n in atTop, scale a (n+1) ≤ 2 * scale a n := by
  filter_upwards [h.inverse_ratio.eventually_le_const (show (1:ℝ) < 2 by norm_num)] with n hn
  have hp := h.pos_real n
  have he : scale a (n+1) = ((a n : ℝ)^2 / a (n+1)) * scale a n := by
    unfold scale
    rw [denominator_succ, Nat.cast_mul]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right hn (scale_nonneg a n)

theorem scale_decay :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, scale a n ^ 2 * 2^n / a n ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.scale_double.and h.eventually_eight)
  refine ⟨scale a N ^ 2 * 2^N / a N, by positivity, eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    obtain ⟨hw,ha⟩ := hN k hk
    refine le_trans ?_ ih
    rw [div_le_div_iff₀ (h.pos_real (k+1)) (h.pos_real k), pow_succ (2 : ℝ)]
    have hh := pow_le_pow_left₀ (scale_nonneg a _) hw 2
    have hh' := mul_le_mul_of_nonneg_right hh
      (show 0 ≤ (2:ℝ)^k * a k by positivity)
    have hh'' := mul_le_mul_of_nonneg_left ha
      (show 0 ≤ scale a k ^ 2 * 2^k by positivity)
    linarith

theorem scale_comparison (s : Orbit a) {q : ℕ} (hd : s.D = denominator a q)
    (hc : ∀ n, (s.C n : ℝ) = s.D n * tail a n) :
    ∀ᶠ n in atTop, (s.C n : ℝ) ≤ 2 * q * scale a n := by
  filter_upwards [h.tail_upper] with n hn
  have hD : s.D n = q * denominator a 1 n := by simp [hd, denominator]
  rw [hc, hD, Nat.cast_mul]
  apply le_trans (mul_le_mul_of_nonneg_left hn (by positivity))
  unfold scale
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem scale_lower : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, 1 ≤ K * scale a n ^ 2 := by
  obtain ⟨s,q,_,hd,hc⟩ := h.exists_orbit
  refine ⟨(2 * (q : ℝ))^2, by positivity, ?_⟩
  filter_upwards [h.scale_comparison s hd hc] with n hn
  have hp : (1:ℝ) ≤ s.C n := by exact_mod_cast s.posC n
  simpa only [one_pow, mul_pow] using pow_le_pow_left₀ zero_le_one (hp.trans hn) 2

theorem slope_growth (hb : SlowSlopes a b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop, |slope a b n| ≤ L * 2^n := by
  obtain ⟨K,hK,hb'⟩ := hb
  obtain ⟨B,hB,hW⟩ := h.scale_lower
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb'.and hW)
  let L := |slope a b N| + B*K
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨L, hL, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  have hpow (k : ℕ) : L ≤ L * 2^k :=
    le_mul_of_one_le_right hL (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  induction n, hn using Nat.le_induction with
  | base => exact le_trans (le_add_of_nonneg_right (mul_nonneg hB hK)) (hpow N)
  | succ k hk ih =>
    obtain ⟨hk1,hk2⟩ := hN k hk
    have hu := mul_le_mul_of_nonneg_right hk2 (abs_nonneg (slope a b (k+1) - slope a b k))
    have hv := mul_le_mul_of_nonneg_left hk1 hB
    have hw : B*K ≤ L := le_add_of_nonneg_left (abs_nonneg _)
    rw [pow_succ]
    linarith [abs_sub_abs_le_abs_sub (slope a b (k+1)) (slope a b k), hpow k]

theorem slope_geometric (hb : SlowSlopes a b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop, ∀ j : ℕ,
      ‖weighted a b (j+n)‖ ≤ L * 2^n / a n * ((1:ℝ)/2)^j := by
  obtain ⟨L,hL,hb'⟩ := h.slope_growth hb
  let f (n : ℕ) := 4 * L * 2^n / a n
  have bound : ∀ᶠ n in atTop, ‖weighted a b n‖ ≤ f n := by
    filter_upwards [hb', (tendsto_add_atTop_nat 1).eventually h.tail_upper,
      h.inverse_ratio.eventually_le_const (show (1:ℝ) < 2 by norm_num)] with n hn ht hr
    change tail a (n+1) ≤ (a (n+1) : ℝ)⁻¹ * 2 at ht
    have hp := h.pos_real n
    have hp' := h.pos_real (n+1)
    rw [slope, abs_div, abs_of_pos hp, div_le_iff₀ hp] at hn
    rw [Real.norm_eq_abs, weighted, abs_mul, abs_of_pos (h.tail_pos _)]
    apply le_trans (mul_le_mul hn ht (h.tail_pos _).le (by positivity))
    have he := (div_le_iff₀ hp').mp hr
    unfold f
    field_simp
    linarith [mul_le_mul_of_nonneg_left he hL]
  have step : ∀ᶠ n in atTop, f (n+1) ≤ f n * ((1:ℝ)/2) := by
    filter_upwards [h.eventually_eight] with n hn
    have hp := h.pos_real n
    have hp' := h.pos_real (n+1)
    have h4 : 4 * (a n : ℝ) ≤ a (n+1) := by linarith
    unfold f
    rw [pow_succ]
    field_simp
    linarith [mul_le_mul_of_nonneg_left h4 hL]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (bound.and step)
  refine ⟨4*L, by positivity, eventually_atTop.mpr ⟨N, fun n hn j => ?_⟩⟩
  apply le_trans (hN (j+n) (by omega)).1
  induction j with
  | zero => simp [f]
  | succ k ih =>
    rw [show k.succ+n = k+n+1 by omega, pow_succ ((1:ℝ)/2), ← mul_assoc]
    exact (hN (k+n) (by omega)).2.trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem slopes_summable_norm (hb : SlowSlopes a b) : Summable (fun n => ‖weighted a b n‖) := by
  obtain ⟨L,_,hL⟩ := h.slope_geometric hb
  obtain ⟨n,hn⟩ := hL.exists
  apply (summable_nat_add_iff n).mp
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn (hg.mul_left _)

theorem slope_tail_bound (hb : SlowSlopes a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, |weightedTail a b n| ≤ M * 2^n * tail a n := by
  obtain ⟨L,hL,hg⟩ := h.slope_geometric hb
  refine ⟨2 * L, by positivity, ?_⟩
  filter_upwards [hg] with n hn
  have hs := (summable_nat_add_iff n).mpr (h.slopes_summable_norm hb)
  have hc := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have ht := hs.tsum_le_tsum hn (hc.mul_left (L * 2^n / a n))
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at ht
  rw [weightedTail, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans (ht.trans ?_)
  rw [h.tail_step n, div_eq_mul_inv]
  have he := mul_nonneg (show 0 ≤ L * 2^n by positivity) (h.tail_pos (n+1)).le
  norm_num
  linarith

end Hypotheses
end Erdos243
