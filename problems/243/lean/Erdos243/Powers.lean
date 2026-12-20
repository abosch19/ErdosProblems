module

public import Erdos243.RankWeights

/-!
# Rational sums with normalized weights close to algebraic numbers

A bounded slope within O(1/a(n)) of a real number whose fixed power has
a controlled denominator can be compared exactly with an integer residue.
-/

@[expose] public section

open Filter Topology
noncomputable section

namespace Erdos243

variable {a : ℕ → ℕ} {b z : ℕ → ℤ}

namespace Orbit

theorem upper_factor (s : Orbit a) {L : ℝ} (hL : 1 < L) :
    ∀ᶠ n in atTop, (s.C (n+1) : ℝ) ≤ L * s.C n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (L-1))
  have hk' := (div_lt_iff₀ (by linarith : 0 < L-1)).mp hk
  filter_upwards [s.small k] with n hn
  have hh : (k : ℝ) * |(s.C (n+1) : ℝ) - s.C n| < s.C n := by exact_mod_cast hn
  have hp : (0 : ℝ) < k := by
    exact lt_trans (by positivity : 0 < 1 / (L - 1)) hk
  apply le_of_mul_le_mul_left _ hp
  have hx := mul_le_mul_of_nonneg_left (le_abs_self ((s.C (n+1) : ℝ) - s.C n)) hp.le
  linarith [mul_le_mul_of_nonneg_right hk'.le (Nat.cast_nonneg (α := ℝ) (s.C n))]

/-- Geometric growth of an integer residue is impossible under a bound by C. -/
theorem vanishes_of_growth (s : Orbit a) {B L : ℝ} (hL : 1 < L)
    (hu : ∀ᶠ n in atTop, |(z n : ℝ)| ≤ B * s.C n)
    (hg : ∀ᶠ n in atTop, L * |(z n : ℝ)| ≤ |(z (n+1) : ℝ)|) :
    ∀ᶠ n in atTop, z n = 0 := by
  let K := (1+L)/2
  have hk : 1 < K := by unfold K; linarith
  have hkp : 0 < K := zero_lt_one.trans hk
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.and (hg.and (s.upper_factor hk)))
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn
  by_contra hz
  have hp : 0 < |(z n : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
  have hc : (0 : ℝ) < s.C n := by exact_mod_cast s.posC _
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left (hp.le.trans (hN n hn).1) hc
  have hd (j : ℕ) : (L/K)^j * |(z n : ℝ)| ≤ B * s.C n := by
    have hu' (i : ℕ) : (s.C (n+i) : ℝ) ≤ K^i * s.C n := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← Nat.add_assoc, pow_succ', mul_assoc]
        exact (hN (n+i) (by omega)).2.2.trans (mul_le_mul_of_nonneg_left ih hkp.le)
    have hl (i : ℕ) : L^i * |(z n : ℝ)| ≤ |(z (n+i) : ℝ)| := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← Nat.add_assoc, pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hL).le).trans
          (hN (n+i) (by omega)).2.1
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hkp j)]
    exact (hl j).trans (((hN (n+j) (by omega)).1).trans
      ((mul_le_mul_of_nonneg_left (hu' j) hb).trans_eq (by ring)))
  have ht := tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < L/K from (one_lt_div hkp).mpr (by unfold K; linarith))
  obtain ⟨j,hj⟩ := (ht.eventually (eventually_gt_atTop (B * s.C n / |(z n : ℝ)|))).exists
  exact (not_lt_of_ge (hd j)) ((div_lt_iff₀ hp).mp hj)

end Orbit

namespace Hypotheses
variable (h : Hypotheses a)
include h

theorem numerator_decay (s : Orbit a) (k : ℕ) :
    Tendsto (fun n => (s.C n : ℝ)^k / a n) atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num)
  filter_upwards [s.eventually_double,
    h.ratio.eventually_const_le (show (1:ℝ)/2 < 1 by norm_num),
    h.tends_to_infinity.eventually (eventually_ge_atTop (4 * (2:ℝ)^k))] with n hc hr ha
  have hp := h.pos_real n
  have hp' := h.pos_real (n+1)
  have he := (le_div_iff₀ (pow_pos hp 2)).mp hr
  have hh : 2 * (2:ℝ)^k * a n ≤ a (n+1) := by nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have hw := pow_le_pow_left₀ (Nat.cast_nonneg _) hc k
  rw [mul_pow] at hw
  field_simp
  linarith [mul_le_mul_of_nonneg_right hw hp.le,
    mul_le_mul_of_nonneg_right hh (show 0 ≤ (s.C n : ℝ)^k by positivity)]

theorem bounded_residue_estimate (s : Orbit a)
    (hc : ∀ n, (s.C n : ℝ) = s.D n * tail a n)
    {K : ℝ} (hb : ∀ᶠ n in atTop, |slope a b n| ≤ K)
    {y : ℚ} (hy : (∑' i, weighted a b i) = (y : ℝ)) :
    ∃ z : ℕ → ℤ, (∀ n, z (n+1) = (a n : ℤ) * z n - (y.den : ℤ) * b n * s.C (n+1)) ∧
      (∀ᶠ n in atTop, |(z n : ℝ)| ≤ y.den * 2 * K * s.C n) ∧
      (∀ᶠ n in atTop, |(z n : ℝ) / s.C (n+1) - y.den * slope a b n| ≤
        y.den * 2 * K / a n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.and (h.weighted_factor (L := 2) (by norm_num)))
  have ht (n : ℕ) (hn : N ≤ n) := h.bounded_slope_tail (m := n)
    (fun i hi => (hN i (hn.trans hi)).2) (fun i hi => (hN i (hn.trans hi)).1)
  obtain ⟨z,hz,step⟩ := companion_integers s hc (ht N le_rfl).1.of_norm hy
  have hu : ∀ᶠ n in atTop, |(z n : ℝ)| ≤ y.den * 2 * K * s.C n := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hz, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (y.den : ℝ) * s.D n), hc]
    exact (mul_le_mul_of_nonneg_left (ht n hn).2 (by positivity)).trans_eq (by ring)
  refine ⟨z, step, hu, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hu] with n hn
  have hp := h.pos_real n
  have hcp : (0 : ℝ) < s.C (n+1) := by exact_mod_cast s.posC _
  have he : (z (n+1) : ℝ) = (a n : ℝ) * z n - (y.den : ℝ) * b n * s.C (n+1) := by
    exact_mod_cast step n
  have eq : (z n : ℝ) / s.C (n+1) - y.den * slope a b n =
      (z (n+1) : ℝ) / s.C (n+1) / a n := by
    rw [he, slope]
    field_simp
  rw [eq, abs_div, abs_of_pos hp, abs_div, abs_of_pos hcp, div_le_div_iff_of_pos_right hp,
    div_le_iff₀ hcp]
  exact hn

/-- An approximation at scale 1/a(n) forces equality after taking powers.
The only permitted denominator of f(n)^t here is a divisor of C(n)^k. -/
theorem exact_powers (s : Orbit a) {f : ℕ → ℝ} {M H : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᶠ n in atTop, |(z n : ℝ) / s.C (n+1) - f n| ≤ M / a n)
    (hf : ∀ᶠ n in atTop, |f n| ≤ H) (k t : ℕ)
    (hint : ∀ᶠ n in atTop, ∃ d : ℤ, (s.C n : ℝ)^k * (f n)^t = d) :
    ∀ᶠ n in atTop, ((z n : ℝ) / s.C (n+1))^t = (f n)^t := by
  let B := (2 : ℝ)^t * M * t * (M+H)^(t-1)
  have hl := (h.numerator_decay s (k+t)).const_mul B
  rw [mul_zero] at hl
  filter_upwards [hu, hf, hint, s.eventually_double,
    hl.eventually_lt_const zero_lt_one] with n he hb hi hd hlt
  obtain ⟨d,hint'⟩ := hi
  let u := (z n : ℝ) / s.C (n+1)
  have hC : (0 : ℝ) < s.C n := by exact_mod_cast s.posC _
  have hC' : (0 : ℝ) < s.C (n+1) := by exact_mod_cast s.posC _
  have ha := h.pos_real n
  have h1 : (1:ℝ) ≤ a n := by exact_mod_cast h.pos n
  have hm : max |u| |f n| ≤ M+H := by
    refine max_le ?_ (hb.trans (le_add_of_nonneg_left hM))
    have hh := he.trans (div_le_self hM h1)
    change |u - f n| ≤ M at hh
    linarith [abs_sub_abs_le_abs_sub u (f n)]
  have he' : |u^t - (f n)^t| ≤ M / a n * t * (M+H)^(t-1) := by
    apply (abs_pow_sub_pow_le u (f n) t).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
      (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hm _)
      (by positivity) (by positivity)
  let e : ℤ := (s.C n : ℤ)^k * z n ^ t - (s.C (n+1) : ℤ)^t * d
  have heq : (e : ℝ) = (s.C n : ℝ)^k * (s.C (n+1) : ℝ)^t * (u^t - (f n)^t) := by
    unfold e u
    push_cast
    rw [← hint', div_pow]
    field_simp
  have hsmall : |(e : ℝ)| < 1 := by
    rw [heq, abs_mul, abs_of_pos (by positivity :
      0 < (s.C n : ℝ)^k * (s.C (n+1) : ℝ)^t)]
    refine lt_of_le_of_lt ?_ hlt
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hC'.le hd t) (pow_nonneg hC.le k)) he' (abs_nonneg _) (by positivity))
    unfold B
    rw [pow_add, mul_pow]
    exact le_of_eq (by ring)
  have he0 : e = 0 := by
    by_contra hn
    have hh : (1 : ℝ) ≤ |(e : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    exact (not_lt_of_ge hh) hsmall
  rw [he0, Int.cast_zero] at heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left (by positivity))

/-- A fixed excess over one in the rounding term produces geometric growth
of the residue. A rational weighted sum is then possible only for finite support. -/
theorem finite_support_of_power_gap (s : Orbit a)
    (hc : ∀ n, (s.C n : ℝ) = s.D n * tail a n)
    {f : ℕ → ℝ} {K M L : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 1 < L)
    (hf : ∀ᶠ n in atTop, |f n| ≤ K)
    (hround : ∀ᶠ n in atTop, |(b n : ℝ) - a n * f n| ≤ M)
    (hgap : ∀ᶠ n in atTop, ((a n : ℝ)+L) * |f n| ≤ |(b n : ℝ)|)
    (k : ℕ) {t : ℕ} (ht : 0 < t)
    (hint : ∀ᶠ n in atTop, ∃ d : ℤ, (s.C n : ℝ)^k * (f n)^t = d)
    {y : ℚ} (hy : (∑' i, weighted a b i) = (y : ℝ)) :
    ∀ᶠ n in atTop, b n = 0 := by
  have he : ∀ᶠ n in atTop, |slope a b n - f n| ≤ M / a n := by
    filter_upwards [hround] with n hn
    have hp := h.pos_real n
    rw [slope, div_sub' hp.ne', abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right hn hp.le
  have hb : ∀ᶠ n in atTop, |slope a b n| ≤ M+K := by
    filter_upwards [he,hf] with n hn hk
    have hh := hn.trans (div_le_self hM (by exact_mod_cast h.pos n))
    linarith [abs_sub_abs_le_abs_sub (slope a b n) (f n)]
  obtain ⟨z,step,hz,hu⟩ := h.bounded_residue_estimate s hc hb hy
  let v := (y.den : ℝ)
  have hv : 0 < v := by unfold v; exact_mod_cast y.den_pos
  have ha : ∀ᶠ n in atTop, |(z n : ℝ) / s.C (n+1) - v * f n| ≤
      (v * 2 * (M+K) + v * M) / a n := by
    filter_upwards [he,hu] with n hn hw
    apply le_trans (abs_sub_le _ (v * slope a b n) _)
    rw [← mul_sub, abs_mul, abs_of_pos hv, add_div, mul_div_assoc v M]
    exact add_le_add hw (mul_le_mul_of_nonneg_left hn hv.le)
  have heq := h.exact_powers s (f := fun n => v * f n) (H := v*K)
    (by positivity) ha
    (by
      filter_upwards [hf] with n hn
      rw [abs_mul, abs_of_pos hv]
      exact mul_le_mul_of_nonneg_left hn hv.le) k t (by
      filter_upwards [hint] with n hn
      obtain ⟨d,hd⟩ := hn
      refine ⟨(y.den : ℤ)^t * d, ?_⟩
      push_cast
      rw [mul_pow, mul_left_comm, hd])
  have hg : ∀ᶠ n in atTop, L * |(z n : ℝ)| ≤ |(z (n+1) : ℝ)| := by
    filter_upwards [heq,hgap] with n hn hb'
    have hcp : (0 : ℝ) < s.C (n+1) := by exact_mod_cast s.posC _
    have hh := congrArg (abs : ℝ → ℝ) hn
    rw [abs_pow, abs_pow] at hh
    have hh' := (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) ht.ne').mp hh
    rw [abs_div, abs_of_pos hcp, abs_mul, abs_of_pos hv, div_eq_iff hcp.ne'] at hh'
    have hs : (z (n+1) : ℝ) = (a n : ℝ) * z n - v * b n * s.C (n+1) := by
      unfold v
      exact_mod_cast step n
    rw [hs, abs_sub_comm]
    refine le_trans ?_ (abs_sub_abs_le_abs_sub _ _)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hv, abs_of_pos hcp, abs_of_pos (h.pos_real n), hh']
    linarith [mul_le_mul_of_nonneg_left hb' (mul_pos hv hcp).le]
  have hzero := s.vanishes_of_growth hL hz hg
  filter_upwards [hzero, (tendsto_add_atTop_nat 1).eventually hzero] with n hn hn1
  change z (n+1) = 0 at hn1
  have eq := step n
  rw [hn,hn1,mul_zero,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at eq
  have hp : (s.C (n+1) : ℤ) ≠ 0 := by exact_mod_cast (s.posC _).ne'
  have hv' : (y.den : ℤ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hp)).resolve_left hv'

end Hypotheses
end Erdos243
