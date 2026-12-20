module

public import Erdos243.Tails

/-!
# The converse construction

Every positive integral orbit with relatively small jumps has the stated
quadratic growth and rational reciprocal tails. Strict increase follows
after a finite shift without an extra hypothesis on the multipliers.
-/

@[expose] public section

noncomputable section
open Filter Topology

namespace Erdos243.Orbit

variable {a : ℕ → ℕ} (s : Orbit a)

def heightRatio (n : ℕ) : ℝ := (s.C (n+1) : ℝ) / s.C n

def inverseTail (n : ℕ) : ℝ := (s.D n : ℝ) / s.C n

theorem heightRatio_pos (n : ℕ) : 0 < s.heightRatio n :=
  div_pos (by exact_mod_cast s.posC (n+1)) (by exact_mod_cast s.posC n)

theorem inverseTail_pos (n : ℕ) : 0 < s.inverseTail n :=
  div_pos (by exact_mod_cast s.posD n) (by exact_mod_cast s.posC n)

theorem multiplier_eq (n : ℕ) :
    (a n : ℝ) = s.heightRatio n + s.inverseTail n := by
  have hc : (0 : ℝ) < s.C n := by exact_mod_cast s.posC n
  unfold heightRatio inverseTail
  rw [← add_div, eq_div_iff hc.ne']
  exact_mod_cast (s.stepC n).symm

include s

theorem multiplier_pos (n : ℕ) : 0 < a n := by
  have hh := add_pos (s.heightRatio_pos n) (s.inverseTail_pos n)
  rw [← s.multiplier_eq n] at hh
  exact_mod_cast hh

theorem heightRatio_limit : Tendsto s.heightRatio atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hk0 : (0 : ℝ) < k := (one_div_pos.mpr hε).trans hk
  filter_upwards [s.small k] with n hn
  have hc : (0 : ℝ) < s.C n := by exact_mod_cast s.posC n
  have ht : (k : ℝ) * |(s.C (n+1) : ℝ) - s.C n| < s.C n := by exact_mod_cast hn
  rw [Real.dist_eq, heightRatio, div_sub_one hc.ne', abs_div, abs_of_pos hc]
  apply lt_trans _ ((one_div_lt hk0 hε).mpr hk)
  rw [div_lt_div_iff₀ hc hk0]
  linarith

theorem inverseTail_step (n : ℕ) :
    s.inverseTail (n+1) = s.inverseTail n + s.inverseTail n ^ 2 / s.heightRatio n := by
  have hc : (0 : ℝ) < s.C n := by exact_mod_cast s.posC n
  have hd : (0 : ℝ) < s.C (n+1) := by exact_mod_cast s.posC (n+1)
  have he := s.multiplier_eq n
  unfold heightRatio inverseTail at he ⊢
  rw [s.stepD, Nat.cast_mul, he]
  field_simp

theorem inverseTail_limit : Tendsto s.inverseTail atTop atTop := by
  have hm : Monotone s.inverseTail := monotone_nat_of_le_succ (by
    intro n
    rw [s.inverseTail_step n]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (s.heightRatio_pos n).le))
  let b := s.inverseTail 0 ^ 2 / 2
  have hb : 0 < b := half_pos (sq_pos_of_pos (s.inverseTail_pos 0))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (s.heightRatio_limit.eventually_lt_const (show (1 : ℝ) < 2 by norm_num))
  have hl (k : ℕ) : b * k ≤ s.inverseTail (N+k) := by
    induction k with
    | zero => simpa using (s.inverseTail_pos N).le
    | succ k ih =>
      have hh := hN (N+k) (by omega)
      have hd : b ≤ s.inverseTail (N+k)^2 / s.heightRatio (N+k) :=
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (s.inverseTail_pos 0).le
          (hm (Nat.zero_le _)) 2) (s.heightRatio_pos _) hh.le
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, s.inverseTail_step (N+k)]
      exact add_le_add ih hd
  apply hm.tendsto_atTop_atTop
  intro r
  obtain ⟨k,hk⟩ := exists_nat_gt (r/b)
  exact ⟨N+k, ((div_lt_iff₀ hb).mp hk).le.trans (by rw [mul_comm]; exact hl k)⟩

theorem multiplier_limit : Tendsto (fun n => (a n : ℝ)) atTop atTop := by
  refine (s.heightRatio_limit.add_atTop s.inverseTail_limit).congr' ?_
  exact Eventually.of_forall fun n => (s.multiplier_eq n).symm

theorem quadratic_growth : Tendsto (fun n => (a (n+1) : ℝ) / (a n : ℝ)^2) atTop (𝓝 1) := by
  have h1 := (s.heightRatio_limit.comp (tendsto_add_atTop_nat 1)).div_atTop
    (s.multiplier_limit.atTop_mul_atTop₀ s.multiplier_limit)
  have h2 := (s.heightRatio_limit.inv₀ one_ne_zero).sub
    (tendsto_inv_atTop_zero.comp s.multiplier_limit)
  have h3 := h1.add h2
  rw [inv_one, sub_zero, zero_add] at h3
  apply h3.congr'
  refine Eventually.of_forall fun n => ?_
  change s.heightRatio (n+1) / ((a n : ℝ) * a n) +
    ((s.heightRatio n)⁻¹ - (a n : ℝ)⁻¹) = (a (n+1) : ℝ) / (a n : ℝ)^2
  rw [s.multiplier_eq (n+1), s.inverseTail_step n, s.multiplier_eq n]
  have hr := s.heightRatio_pos n
  have ht := s.inverseTail_pos n
  field_simp
  ring

theorem eventually_increasing : ∀ᶠ n in atTop, a n < a (n+1) := by
  filter_upwards [s.quadratic_growth.eventually_const_lt (show (1 : ℝ)/2 < 1 by norm_num),
    tendsto_atTop.mp s.multiplier_limit 2] with n h hn
  have hp : (0 : ℝ) < a n := by exact_mod_cast s.multiplier_pos n
  have ht := (lt_div_iff₀ (pow_pos hp 2)).mp h
  have hl : (a n : ℝ) < a (n+1) := by nlinarith
  exact_mod_cast hl

/-- No limit on the original reciprocal sum is needed for this identity. -/
theorem sum_from_orbit (k : ℕ) :
    HasSum (fun n => (a (n+k) : ℝ)⁻¹) ((s.C k : ℝ) / s.D k) := by
  let f := fun n => (s.C (n+k) : ℝ) / s.D (n+k)
  have he (n : ℕ) : (a (n+k) : ℝ)⁻¹ = f n - f (n+1) := by
    have hh : (s.C (n+k+1) : ℝ) + s.D (n+k) =
        (a (n+k) : ℝ) * s.C (n+k) := by exact_mod_cast s.stepC (n+k)
    have hd : (0 : ℝ) < s.D (n+k) := by exact_mod_cast s.posD (n+k)
    have ha : (0 : ℝ) < a (n+k) := by exact_mod_cast s.multiplier_pos (n+k)
    unfold f
    rw [show n+1+k = n+k+1 by omega, s.stepD, Nat.cast_mul]
    field_simp
    linarith
  have ht : Tendsto f atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (s.inverseTail_limit.comp (tendsto_add_atTop_nat k))
    simpa only [Function.comp_def, inverseTail, inv_div] using h
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
  have hs := (tendsto_const_nhds (x := f 0) (f := atTop)).sub ht
  rw [sub_zero] at hs
  have hz : f 0 = (s.C k : ℝ) / s.D k := by simp [f]
  rw [← hz]
  apply hs.congr'
  filter_upwards with n
  simp only [he, Finset.sum_range_sub']

theorem tail_from_orbit (k : ℕ) : tail a k = (s.C k : ℝ) / s.D k :=
  (s.sum_from_orbit k).tsum_eq

theorem hypotheses_shift (k : ℕ) (hk : ∀ i ≥ k, a i < a (i+1)) :
    Hypotheses (fun n => a (n+k)) := by
  refine ⟨fun i => s.multiplier_pos (i+k), strictMono_nat_of_lt_succ ?_, ?_, ?_⟩
  · intro i
    simpa only [add_assoc, add_comm 1 k] using hk (i+k) (by omega)
  · simpa only [Function.comp_def, add_assoc, add_comm 1 k] using
      s.quadratic_growth.comp (tendsto_add_atTop_nat k)
  · refine ⟨(s.C k : ℚ) / s.D k, ?_⟩
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    exact (s.sum_from_orbit k).tsum_eq

theorem hypotheses_of_increasing (ha : StrictMono a) : Hypotheses a := by
  simpa using s.hypotheses_shift 0 (fun i _ => ha (Nat.lt_succ_self i))

end Erdos243.Orbit

namespace Erdos243

/-- An arithmetic reformulation without monotonicity or the real sum. -/
theorem conjecture_iff_orbits :
    Conjecture ↔ ∀ (a : ℕ → ℕ), Orbit a → Sylvester a := by
  constructor
  · intro H a s
    obtain ⟨k,hk⟩ := eventually_atTop.mp s.eventually_increasing
    obtain ⟨N,hN⟩ := H _ (s.hypotheses_shift k hk)
    refine ⟨N+k,fun i hi => ?_⟩
    have ht := hN (i-k) (by omega)
    dsimp only at ht
    rw [show i-k+1+k = i+1 by omega, show i-k+k = i by omega] at ht
    exact ht
  · intro H a ha
    obtain ⟨s,_⟩ := ha.exists_orbit
    exact H a s

end Erdos243
end
