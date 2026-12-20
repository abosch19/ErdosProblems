module

public import Erdos243.Slopes
public import Erdos243.Brackets

/-!
# Rational sums with slowly varying normalized weights

The variation bound has the scale W(n)^(-2). Two consecutive rational
approximations to the slopes have a bounded cross-product. This forces
Sylvester recurrence whenever the weighted sum is rational and the
weights have infinite support.
-/

@[expose] public section

open Filter Topology
noncomputable section

namespace Erdos243

variable {a : ℕ → ℕ} {b z : ℕ → ℤ}

/-- A perturbation bounded by a constant times 2^n / a(n) preserves the variation bound. -/
theorem SlowSlopes.of_approx {f g : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ᶠ n in atTop, |g n - f n| ≤ M * 2^n / a n)
    (ha : StrictMono a) (hp : ∀ n, 0 < (a n : ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ᶠ n in atTop, scale a n ^ 2 * |f (n+1) - f n| ≤ K)
    {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ᶠ n in atTop, scale a n ^ 2 * 2^n / a n ≤ B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop, scale a n ^ 2 * |g (n+1) - g n| ≤ L := by
  refine ⟨K + 3*M*B, by positivity, ?_⟩
  filter_upwards [hx, (tendsto_add_atTop_nat 1).eventually hx, hf, hw] with n hn hn1 hfn hwn
  change |g (n+1) - f (n+1)| ≤ M * 2^(n+1) / a (n+1) at hn1
  have ha' : (a n : ℝ) ≤ a (n+1) := by exact_mod_cast (ha (Nat.lt_succ_self n)).le
  have he := hn1.trans (div_le_div_of_nonneg_left (by positivity) (hp n) ha')
  rw [pow_succ] at he
  have hab : |g (n+1) - g n| ≤ |f (n+1) - f n| + 3*M*2^n / a n := by
    have hh := abs_sub_le (g (n+1)) (f (n+1)) (g n)
    have hh' := abs_sub_le (f (n+1)) (f n) (g n)
    rw [abs_sub_comm (f n) (g n)] at hh'
    simp only [div_eq_mul_inv] at he hn ⊢
    linarith
  have hmm := mul_le_mul_of_nonneg_left hwn hM
  have hm := mul_le_mul_of_nonneg_left hab (sq_nonneg (scale a n))
  simp only [div_eq_mul_inv] at hmm hm
  linarith

namespace Hypotheses
variable (h : Hypotheses a)
include h

theorem scaled_cross_bound (s : Orbit a) {q : ℕ} (hd : s.D = denominator a q)
    (hc : ∀ n, (s.C n : ℝ) = s.D n * tail a n) :
    ∀ᶠ n in atTop, (s.C (n+1) : ℝ) * s.C (n+2) ≤ 32 * (q : ℝ)^2 * scale a n ^ 2 := by
  filter_upwards [h.scale_comparison s hd hc, s.eventually_double,
    (tendsto_add_atTop_nat 1).eventually s.eventually_double] with n hn he he1
  change (s.C (n+2) : ℝ) ≤ 2 * s.C (n+1) at he1
  have h1 : (s.C (n+1) : ℝ) ≤ 4 * q * scale a n := by linarith
  have h2 : (s.C (n+2) : ℝ) ≤ 8 * q * scale a n := by linarith
  have hp := scale_nonneg a n
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)

theorem slope_approximation (s : Orbit a)
    (hc : ∀ n, (s.C n : ℝ) = s.D n * tail a n)
    (hb : SlowSlopes a b) {v : ℕ}
    (hz : ∀ n, (z n : ℝ) = v * (s.D n : ℝ) * weightedTail a b n)
    (hstep : ∀ n, z (n+1) = (a n : ℤ) * z n - (v : ℤ) * b n * s.C (n+1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
      |(z n : ℝ) / s.C (n+1) - v * slope a b n| ≤ M * 2^n / a n := by
  obtain ⟨L,hL,hb'⟩ := h.slope_tail_bound hb
  refine ⟨2 * v * L, by positivity, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hb'] with n hn
  change |weightedTail a b (n+1)| ≤ L * 2^(n+1) * tail a (n+1) at hn
  have hp := h.pos_real n
  have hcp : (0 : ℝ) < s.C (n+1) := by exact_mod_cast s.posC (n+1)
  have he : (z (n+1) : ℝ) = (a n : ℝ) * z n - (v : ℝ) * b n * s.C (n+1) := by
    exact_mod_cast hstep n
  have eq : (z n : ℝ) / s.C (n+1) - v * slope a b n =
      (z (n+1) : ℝ) / s.C (n+1) / a n := by
    rw [he, slope]
    field_simp
  rw [eq, abs_div, abs_of_pos hp, abs_div, abs_of_pos hcp, div_le_div_iff_of_pos_right hp,
    div_le_iff₀ hcp, hz, hc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (v : ℝ) * s.D (n+1))]
  rw [pow_succ] at hn
  have hm := mul_le_mul_of_nonneg_left hn
    (show (0:ℝ) ≤ (v : ℝ) * s.D (n+1) by positivity)
  linarith

theorem sylvester_of_slow_slopes (hb : SlowSlopes a b)
    (hf : ∃ᶠ n in atTop, b n ≠ 0) {r : ℚ} (hr : (∑' i, weighted a b i) = (r : ℝ)) :
    Sylvester a := by
  obtain ⟨s,q,_,hd,hc⟩ := h.exists_orbit
  obtain ⟨z,hz,step⟩ := companion_integers s hc (h.slopes_summable_norm hb).of_norm hr
  obtain ⟨M,hM,hx⟩ := h.slope_approximation s hc hb hz step
  obtain ⟨B,hB,hw⟩ := h.scale_decay
  obtain ⟨K,hK,hf'⟩ := hb
  let f (n : ℕ) := (r.den : ℝ) * slope a b n
  let g (n : ℕ) := (z n : ℝ) / s.C (n+1)
  have he : ∀ᶠ n in atTop,
      scale a n ^ 2 * |f (n+1) - f n| ≤ (r.den : ℝ) * K := by
    filter_upwards [hf'] with n hn
    unfold f
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r.den : ℝ)), mul_left_comm]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  obtain ⟨L,hL,hg⟩ := SlowSlopes.of_approx (f := f) (g := g)
    hM hx h.increasing h.pos_real (by positivity) he hB hw
  obtain ⟨H,hH⟩ := exists_nat_gt (32 * (q : ℝ)^2 * L)
  obtain ⟨hl,hnz⟩ := companion_residue s r.den_pos step hf
  apply s.sylvester_of_bounded_cross_products h.increasing hl hnz (B := H)
  filter_upwards [h.scaled_cross_bound s hd hc, hg] with n hn hgn
  have hp : (0 : ℝ) < s.C (n+1) := by exact_mod_cast s.posC (n+1)
  have hp' : (0 : ℝ) < s.C (n+2) := by exact_mod_cast s.posC (n+2)
  have heq : (z n : ℝ) * s.C (n+2) - z (n+1) * s.C (n+1) =
      (s.C (n+1) : ℝ) * s.C (n+2) * (g n - g (n+1)) := by
    unfold g
    field_simp
  have hbnd : |(z n : ℝ) * s.C (n+2) - z (n+1) * s.C (n+1)| ≤ H := by
    rw [heq, abs_mul, abs_of_pos (mul_pos hp hp'), abs_sub_comm (g n)]
    apply le_trans (mul_le_mul_of_nonneg_right hn (abs_nonneg _))
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hgn (by positivity)).trans hH.le
  exact_mod_cast hbnd


end Hypotheses
end Erdos243
