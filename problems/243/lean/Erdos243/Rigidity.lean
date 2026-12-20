module

public import Erdos243.SlowVariation

/-!
# Exact form of weights when the normalized slopes converge

Under the variation bound, integer weights of infinite support with
b(n)/a(n) tending to alpha can give a rational weighted sum only if
the Sylvester recurrence holds and b(n) = alpha (a(n)-1) eventually.
-/

@[expose] public section

open Filter Topology
noncomputable section

namespace Erdos243
variable {a : ℕ → ℕ} {b : ℕ → ℤ} {α : ℝ}

/-- Integer values converging in the reals are eventually equal to the limit. -/
theorem eventually_eq_int_limit {z : ℕ → ℤ}
    (ht : Tendsto (fun n => (z n : ℝ)) atTop (𝓝 α)) :
    ∀ᶠ n in atTop, (z n : ℝ) = α := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp ht (1/2) (by norm_num))
  have he : ∀ᶠ n in atTop, (z n : ℝ) = (z N : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh := dist_triangle_right (z n : ℝ) (z N : ℝ) α
    have hlt : dist (z n : ℝ) (z N : ℝ) < 1 := by linarith [hN n hn, hN N le_rfl]
    rw [Real.dist_eq] at hlt
    have hi : |z n - z N| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at hi
    exact_mod_cast (show z n = z N by omega)
  have heq := tendsto_nhds_unique ht (EventuallyEq.tendsto he)
  rwa [heq]

namespace Hypotheses
variable (h : Hypotheses a)
include h

theorem exp_over_term : Tendsto (fun n => (2 : ℝ)^n / a n) atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num)
  filter_upwards [h.eventually_eight] with n hn
  have hp := h.pos_real n
  have hp' := h.pos_real (n+1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), pow_succ]
  field_simp
  linarith

theorem rounded_slow {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ᶠ n in atTop, |(b n : ℝ) - α * a n| ≤ M * 2^n) :
    SlowSlopes a b ∧ Tendsto (slope a b) atTop (𝓝 α) := by
  have he : ∀ᶠ n in atTop, |slope a b n - α| ≤ M * 2^n / a n := by
    filter_upwards [hx] with n hn
    have hp := h.pos_real n
    rw [slope, div_sub' hp.ne', mul_comm (a n : ℝ) α, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right hn hp.le
  obtain ⟨B,hB,hw⟩ := h.scale_decay
  constructor
  · exact SlowSlopes.of_approx (f := fun _ => α) (g := slope a b)
      hM he h.increasing h.pos_real (K := 0) le_rfl (Eventually.of_forall (by simp)) hB hw
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht := h.exp_over_term.const_mul M
    rw [mul_zero] at ht
    apply tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [he] with n hn
    rwa [Real.norm_eq_abs, ← mul_div_assoc]

theorem slope_rigidity (hb : SlowSlopes a b)
    (ht : Tendsto (slope a b) atTop (𝓝 α)) (hf : ∃ᶠ n in atTop, b n ≠ 0)
    {r : ℚ} (hr : (∑' i, weighted a b i) = (r : ℝ)) :
    Sylvester a ∧ (∀ᶠ n in atTop, (b n : ℝ) = α * ((a n : ℝ) - 1)) := by
  have hs := h.sylvester_of_slow_slopes hb hf hr
  refine ⟨hs, ?_⟩
  obtain ⟨s,q,_,hd,hc⟩ := h.exists_orbit
  obtain ⟨z,hz,step⟩ := companion_integers s hc (h.slopes_summable_norm hb).of_norm hr
  obtain ⟨M,_,hx⟩ := h.slope_approximation s hc hb hz step
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_constant_numerator hs s hd hc)
  let c := s.C N
  have hconst (n : ℕ) (hn : N ≤ n) : s.C n = c := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (hN k hk).trans ih
  have hp : (0 : ℝ) < c := by exact_mod_cast s.posC N
  have hl := h.exp_over_term.const_mul M
  rw [mul_zero] at hl
  have hzero : Tendsto (fun n => (z n : ℝ) / c - r.den * slope a b n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply tendsto_const_nhds.squeeze' hl (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [hx, eventually_ge_atTop N] with n hn hne
    rw [hconst (n+1) (by omega)] at hn
    rwa [sub_zero, Real.norm_eq_abs, ← mul_div_assoc]
  have ht' := (hzero.add (ht.const_mul (r.den : ℝ))).mul_const (c : ℝ)
  rw [zero_add] at ht'
  have hzlim : Tendsto (fun n => (z n : ℝ)) atTop (𝓝 ((r.den : ℝ) * α * c)) := by
    apply ht'.congr'
    exact Eventually.of_forall fun n => by dsimp; rw [sub_add_cancel, div_mul_cancel₀ _ hp.ne']
  have hz' := eventually_eq_int_limit hzlim
  filter_upwards [hz', (tendsto_add_atTop_nat 1).eventually hz', eventually_ge_atTop N]
    with n hn hn1 hnN
  change (z (n+1) : ℝ) = _ at hn1
  have he : (z (n+1) : ℝ) = (a n : ℝ) * z n - (r.den : ℝ) * b n * s.C (n+1) := by
    exact_mod_cast step n
  rw [hn, hn1, hconst (n+1) (by omega)] at he
  have hv : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  apply mul_left_cancel₀ (mul_pos hv hp).ne'
  linarith

theorem rational_tail (i : ℕ) : ∃ t : ℚ, tail a i = (t : ℝ) := by
  obtain ⟨s,_,_,_,hc⟩ := h.exists_orbit
  refine ⟨(s.C i : ℚ) / s.D i, ?_⟩
  have hp : (0 : ℝ) < s.D i := by exact_mod_cast s.posD i
  push_cast
  rw [hc]
  field_simp

theorem rational_prefix (b : ℕ → ℤ) (N : ℕ) :
    ∃ r : ℚ, ∑ i ∈ Finset.range N, weighted a b i = (r : ℝ) := by
  choose t ht using h.rational_tail
  refine ⟨∑ i ∈ Finset.range N, (b i : ℚ) * t (i+1), ?_⟩
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [weighted, ht]
  push_cast
  rfl

theorem eventual_weight_rational (hb : Summable (weighted a b)) {c : ℕ → ℤ}
    (hc : Summable (weighted a c)) {r : ℚ} (hr : (∑' i, weighted a c i) = (r : ℝ))
    {u : ℚ} (hu : ∀ᶠ n in atTop, (b n : ℝ) = (u : ℝ) * c n) :
    ∃ t : ℚ, (∑' i, weighted a b i) = (t : ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  obtain ⟨p,hp⟩ := h.rational_prefix b N
  obtain ⟨q,hq⟩ := h.rational_prefix c N
  have ht : (∑' i, weighted a c (i+N)) = (r : ℝ) - q := by
    have hh := hc.sum_add_tsum_nat_add N
    rw [hr, hq] at hh
    linarith
  have he : (∑' i, weighted a b (i+N)) = (u : ℝ) * ∑' i, weighted a c (i+N) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun i => by rw [weighted, weighted, hN (i+N) (by omega), mul_assoc]
  refine ⟨p + u * (r - q), ?_⟩
  rw [← hb.sum_add_tsum_nat_add N, hp, he, ht]
  push_cast
  rfl

theorem rational_of_exact_weights (hs : Sylvester a) (hb : Summable (weighted a b))
    (he : ∀ᶠ n in atTop, (b n : ℝ) = α * ((a n : ℝ) - 1)) :
    ∃ t : ℚ, (∑' i, weighted a b i) = (t : ℝ) := by
  obtain ⟨j,hj,hj'⟩ := (he.and (tendsto_atTop.mp h.increasing.tendsto_atTop 2)).exists
  let u := (b j : ℚ) / ((a j : ℚ) - 1)
  have heq : α = (u : ℝ) := by
    have h2 : (2 : ℝ) ≤ a j := by exact_mod_cast hj'
    unfold u
    push_cast
    exact (eq_div_iff (by linarith : (a j : ℝ) - 1 ≠ 0)).mpr hj.symm
  obtain ⟨r, hr⟩ := h.sylvester_weight_rational hs
  apply h.eventual_weight_rational hb (h.weighted_summable (h.sylvester_weight_bound hs)) hr
    (u := u)
  filter_upwards [he] with n hn
  rw [hn, heq]
  push_cast
  rfl

/-- Full rationality classification for convergent slopes of infinite support. -/
theorem rational_iff_exact_weights (hb : SlowSlopes a b)
    (ht : Tendsto (slope a b) atTop (𝓝 α)) (hf : ∃ᶠ n in atTop, b n ≠ 0) :
    (∃ r : ℚ, (∑' i, weighted a b i) = (r : ℝ)) ↔
      Sylvester a ∧ (∀ᶠ n in atTop, (b n : ℝ) = α * ((a n : ℝ) - 1)) := by
  constructor
  · rintro ⟨r,hr⟩
    exact h.slope_rigidity hb ht hf hr
  · rintro ⟨hs,he⟩
    exact h.rational_of_exact_weights hs (h.slopes_summable_norm hb).of_norm he

end Hypotheses
end Erdos243
