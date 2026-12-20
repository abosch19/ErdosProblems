module

public import Erdos243.Weighted

/-!
# A second rational sum and the Sylvester recurrence

If an integer sequence b satisfies |b(n)| P(n) ≤ K a(n)^2 eventually and is
nonzero infinitely often, rationality of the weighted sum of the next tails
forces eventual Sylvester recurrence. Conversely the recurrence provides such
a sequence, b(n) = a(n) - 1.
-/

@[expose] public section

open Filter Topology
noncomputable section

namespace Erdos243

variable {a : ℕ → ℕ} {b : ℕ → ℤ}

theorem companion_integers (s : Orbit a)
    (hc : ∀ n, (s.C n : ℝ) = s.D n * tail a n)
    (hb : Summable (weighted a b)) {r : ℚ} (hr : (∑' i, weighted a b i) = (r : ℝ)) :
    ∃ z : ℕ → ℤ, (∀ n, (z n : ℝ) = r.den * (s.D n : ℝ) * weightedTail a b n) ∧
      ∀ n, z (n+1) = (a n : ℤ) * z n - (r.den : ℤ) * b n * s.C (n+1) := by
  let Z (n : ℕ) : ℝ := r.den * (s.D n : ℝ) * weightedTail a b n
  have step (n : ℕ) : Z (n+1) =
      (a n : ℝ) * Z n - (r.den : ℝ) * b n * s.C (n+1) := by
    unfold Z
    rw [weighted_tail_step hb n, hc (n+1), s.stepD, Nat.cast_mul, weighted]
    ring
  have integral (n : ℕ) : ∃ t : ℤ, (t : ℝ) = Z n := by
    induction n with
    | zero =>
      refine ⟨r.num * (s.D 0 : ℤ), ?_⟩
      simp only [Z, weightedTail, add_zero, hr, Rat.cast_def, Int.cast_mul, Int.cast_natCast]
      have hp : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
      field_simp
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨(a k : ℤ) * t - (r.den : ℤ) * b k * s.C (k+1), ?_⟩
      push_cast
      rw [ht, step]
  choose z hz using integral
  refine ⟨z, hz, fun n => ?_⟩
  have he := step n
  rw [← hz, ← hz] at he
  exact_mod_cast he

theorem companion_residue (s : Orbit a) {z : ℕ → ℤ} {v : ℕ} (hvp : 0 < v)
    (step : ∀ n, z (n+1) = (a n : ℤ) * z n - (v : ℤ) * b n * s.C (n+1))
    (hf : ∃ᶠ n in atTop, b n ≠ 0) : s.LinearResidue z ∧ ∃ᶠ n in atTop, z n ≠ 0 := by
  constructor
  · refine Eventually.of_forall fun n => ?_
    rw [step, sub_sub_cancel]
    exact dvd_mul_left _ _
  · by_contra hn
    have hzero : ∀ᶠ n in atTop, z n = 0 := by
      simpa only [not_frequently, not_not] using hn
    obtain ⟨n,hbn,hn0,hn1⟩ := (hf.and_eventually (hzero.and
      ((tendsto_add_atTop_nat 1).eventually hzero))).exists
    change z (n+1) = 0 at hn1
    have he := step n
    rw [hn0, hn1, mul_zero, zero_sub, eq_neg_iff_add_eq_zero, zero_add] at he
    have hdpos : (0 : ℤ) < v := by exact_mod_cast hvp
    have hcpos : (0 : ℤ) < s.C (n+1) := by exact_mod_cast s.posC (n+1)
    exact mul_ne_zero (mul_ne_zero hdpos.ne' hbn) hcpos.ne' he

namespace Hypotheses
variable (h : Hypotheses a)
include h

theorem sylvester_of_companion (hb : WeightBound a b) (hf : ∃ᶠ n in atTop, b n ≠ 0)
    {r : ℚ} (hr : (∑' i, weighted a b i) = (r : ℝ)) : Sylvester a := by
  obtain ⟨s,q,_,hd,hc⟩ := h.exists_orbit
  obtain ⟨z,hz,step⟩ := companion_integers s hc (h.weighted_summable hb) hr
  obtain ⟨B,hB⟩ := h.weighted_remainder_bound hb
  obtain ⟨hl,hnz⟩ := companion_residue s r.den_pos step hf
  apply s.sylvester_of_bounded_residue h.increasing hl (B := r.den * q * B) _ hnz
  filter_upwards [hB] with n hn
  have hD : s.D n = q * denominator a 1 n := by simp [hd, denominator]
  have bound : |(z n : ℝ)| ≤ (r.den : ℝ) * q * B := by
    rw [hz, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r.den : ℝ) * s.D n),
      hD, Nat.cast_mul]
    have hh := mul_le_mul_of_nonneg_left hn
      (show (0:ℝ) ≤ (r.den : ℝ) * q by positivity)
    linarith
  exact_mod_cast bound

/-- The extra weights in the converse have an elementary formula. -/
theorem sylvester_weight_bound (hs : Sylvester a) :
    WeightBound a (fun n => (a n : ℤ) - 1) := by
  obtain ⟨B,hB⟩ := product_le_of_sylvester h.increasing hs
  refine ⟨B, ?_⟩
  filter_upwards [hB] with n hn
  have hp := h.pos n
  have hle : |(a n : ℤ) - 1| ≤ a n := by rw [abs_le]; omega
  apply le_trans (mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg _))
  have hm := Nat.mul_le_mul_right (a n) hn
  rw [sq, ← mul_assoc]
  exact_mod_cast hm

theorem eventually_constant_numerator (hs : Sylvester a) (s : Orbit a)
    {q : ℕ} (hd : s.D = denominator a q)
    (hc : ∀ n, (s.C n : ℝ) = s.D n * tail a n) :
    ∀ᶠ n in atTop, s.C (n+1) = s.C n := by
  obtain ⟨B,hB⟩ := product_le_of_sylvester h.increasing hs
  filter_upwards [hB, h.tail_upper, s.small (2*q*B)] with n hn ht hsm
  have hb : (s.C n : ℝ) ≤ 2 * q * (B : ℝ) := by
    have hD : s.D n ≤ q * (B * a n) := by
      rw [hd]
      simpa only [denominator, one_mul] using Nat.mul_le_mul_left q hn
    have hd' : (s.D n : ℝ) ≤ q * ((B : ℝ) * a n) := by exact_mod_cast hD
    rw [hc]
    apply le_trans (mul_le_mul hd' ht (h.tail_pos n).le (by positivity))
    have ha := h.pos_real n
    field_simp
    linarith
  have hb' : s.C n ≤ 2*q*B := by exact_mod_cast hb
  by_contra hne
  have hj : 1 ≤ |(s.C (n+1) : ℤ) - s.C n| := by
    rw [Int.abs_eq_natAbs]
    omega
  have hh := mul_le_mul_of_nonneg_left hj (Int.natCast_nonneg (2*q*B))
  omega

theorem sylvester_weight_rational (hs : Sylvester a) :
    ∃ r : ℚ, (∑' i, weighted a (fun n => (a n : ℤ) - 1) i) = (r : ℝ) := by
  obtain ⟨s,q,_,hd,hc⟩ := h.exists_orbit
  let b := fun n => (a n : ℤ) - 1
  have hw : WeightBound a b := h.sylvester_weight_bound hs
  have hx (n : ℕ) : tail a n = (s.C n : ℝ) / s.D n := by
    have hp : (0 : ℝ) < s.D n := by exact_mod_cast s.posD n
    rw [hc]
    field_simp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_constant_numerator hs s hd hc)
  have he (n : ℕ) (hn : N ≤ n) : weighted a b n = (a n : ℝ)⁻¹ := by
    have hz : (s.D (n+1) : ℝ) * tail a (n+1) = (s.D n : ℝ) * tail a n := by
      rw [← hc, ← hc, hN n hn]
    rw [s.stepD, Nat.cast_mul, h.tail_step n] at hz
    have hp : (0 : ℝ) < s.D n := by exact_mod_cast s.posD n
    apply mul_left_cancel₀ hp.ne'
    unfold weighted b
    push_cast
    linarith
  let v (i : ℕ) : ℚ := (b i : ℚ) * ((s.C (i+1) : ℚ) / s.D (i+1))
  have hv (i : ℕ) : weighted a b i = (v i : ℝ) := by
    rw [weighted, hx]
    unfold v
    push_cast
    rfl
  refine ⟨(∑ i ∈ Finset.range N, v i) + (s.C N : ℚ) / s.D N, ?_⟩
  change (∑' i, weighted a b i) = _
  rw [← (h.weighted_summable hw).sum_add_tsum_nat_add N]
  have htail : (∑' i, weighted a b (i+N)) = tail a N :=
    tsum_congr fun i => he (i+N) (by omega)
  rw [htail, hx N, Rat.cast_add, Rat.cast_sum, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact congrArg (· + (s.C N : ℝ) / s.D N) (Finset.sum_congr rfl fun i _ => hv i)

theorem companion_of_sylvester (hs : Sylvester a) : HasCompanion a := by
  refine ⟨fun n => (a n : ℤ) - 1, h.sylvester_weight_bound hs, ?_,
    h.sylvester_weight_rational hs⟩
  apply Eventually.frequently
  filter_upwards [tendsto_atTop.mp h.increasing.tendsto_atTop 2] with n hn
  omega

end Hypotheses

/-- An equivalence with the existence of a second rational sum at the indicated scale. -/
theorem sylvester_iff_hasCompanion (h : Hypotheses a) :
    Sylvester a ↔ HasCompanion a := by
  refine ⟨h.companion_of_sylvester, ?_⟩
  rintro ⟨b,hb,hf,r,hr⟩
  exact h.sylvester_of_companion hb hf hr

end Erdos243
