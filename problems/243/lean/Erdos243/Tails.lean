module

public import Erdos243.State
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# From a rational reciprocal sum to an integral orbit

The geometric bound is proved from the original growth assumption. In
particular, no summability assumption is implicit in the use of a total sum.
-/

@[expose] public section

open Filter Topology
noncomputable section

namespace Erdos243

/-- The three conditions on the input. Sequences start at index zero. -/
structure Hypotheses (a : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < a i
  increasing : StrictMono a
  ratio : Tendsto (fun n => (a (n+1) : ℝ) / (a n : ℝ)^2) atTop (𝓝 1)
  rational : ∃ r : ℚ, (∑' i, (a i : ℝ)⁻¹) = (r : ℝ)

/-- The original conjecture. This is a proposition, with no claimed proof. -/
def Conjecture : Prop := ∀ a : ℕ → ℕ, Hypotheses a → Sylvester a

def tail (a : ℕ → ℕ) (n : ℕ) : ℝ := ∑' i, (a (i+n) : ℝ)⁻¹

def denominator (a : ℕ → ℕ) (q n : ℕ) : ℕ :=
  q * ∏ j ∈ Finset.range n, a j

theorem denominator_succ (a : ℕ → ℕ) (q n : ℕ) :
    denominator a q (n+1) = a n * denominator a q n := by
  simp only [denominator, Finset.prod_range_succ]
  ring

namespace Hypotheses

variable {a : ℕ → ℕ} (h : Hypotheses a)
include h

theorem pos_real (n : ℕ) : 0 < (a n : ℝ) := by exact_mod_cast h.pos n

theorem tends_to_infinity : Tendsto (fun n => (a n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h.increasing.tendsto_atTop

theorem eventually_double : ∀ᶠ n in atTop, 2 * (a n : ℝ) ≤ a (n+1) := by
  filter_upwards [h.ratio.eventually_const_le (show (1:ℝ)/2 < 1 by norm_num),
    tendsto_atTop.mp h.tends_to_infinity 4] with n hn h4
  have hp := h.pos_real n
  have he := (le_div_iff₀ (pow_pos hp 2)).mp hn
  nlinarith

theorem geometric_bound : ∀ᶠ n in atTop, ∀ j : ℕ,
    (a (j+n) : ℝ)⁻¹ ≤ (a n : ℝ)⁻¹ * ((1:ℝ)/2)^j := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h.eventually_double
  refine eventually_atTop.mpr ⟨N, fun n hn j => ?_⟩
  induction j with
  | zero => simp
  | succ k ih =>
    rw [show k.succ+n = k+n+1 by omega, pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/2))
    have hp := h.pos_real (k+n)
    have hq := h.pos_real (k+n+1)
    have hd := hN (k+n) (by omega)
    field_simp
    linarith

theorem summable_reciprocals : Summable (fun n => (a n : ℝ)⁻¹) := by
  obtain ⟨n, hn⟩ := h.geometric_bound.exists
  apply (summable_nat_add_iff n).mp
  exact Summable.of_nonneg_of_le (fun _ => by positivity) hn
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)

theorem tail_pos (n : ℕ) : 0 < tail a n := by
  have hs := (summable_nat_add_iff n).mpr h.summable_reciprocals
  exact hs.tsum_pos (fun _ => by positivity) 0 (inv_pos.mpr (h.pos_real (0+n)))

theorem tail_step (n : ℕ) : tail a n = (a n : ℝ)⁻¹ + tail a (n+1) := by
  have hs := (summable_nat_add_iff n).mpr h.summable_reciprocals
  simpa only [tail, zero_add, add_assoc, add_comm 1 n] using hs.tsum_eq_zero_add

theorem tail_upper : ∀ᶠ n in atTop, tail a n ≤ (a n : ℝ)⁻¹ * 2 := by
  filter_upwards [h.geometric_bound] with n hn
  have hs := (summable_nat_add_iff n).mpr h.summable_reciprocals
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he := hs.tsum_le_tsum hn (hg.mul_left (a n : ℝ)⁻¹)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at he
  norm_num at he
  exact he

theorem inverse_ratio :
    Tendsto (fun n => (a n : ℝ)^2 / a (n+1)) atTop (𝓝 1) := by
  simpa only [inv_div, inv_one] using h.ratio.inv₀ one_ne_zero

theorem tail_limit : Tendsto (fun n => (a n : ℝ) * tail a n) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun n => (a n : ℝ) * (a (n+1) : ℝ)⁻¹) atTop (𝓝 0) := by
    have hh := h.inverse_ratio.mul (tendsto_inv_atTop_zero.comp h.tends_to_infinity)
    rw [mul_zero] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    have hp := h.pos_real n
    have hq := h.pos_real (n+1)
    dsimp
    field_simp
  have upper := (tendsto_const_nhds (x := (1:ℝ))).add (hsmall.mul_const 2)
  rw [zero_mul, add_zero] at upper
  refine tendsto_const_nhds.squeeze' upper ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have hp := h.pos_real n
    rw [h.tail_step n, mul_add, mul_inv_cancel₀ hp.ne']
    exact le_add_of_nonneg_right (mul_nonneg hp.le (h.tail_pos _).le)
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually h.tail_upper] with n hn
    have hp := h.pos_real n
    rw [h.tail_step n, mul_add, mul_inv_cancel₀ hp.ne', mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hn hp.le) _

theorem denominator_pos (q : ℕ) (hq : 0 < q) (n : ℕ) : 0 < denominator a q n :=
  Nat.mul_pos hq (Finset.prod_pos fun i _ => h.pos i)

theorem tail_integral (r : ℚ) (hr : (∑' i, (a i : ℝ)⁻¹) = (r : ℝ)) (n : ℕ) :
    ∃ c : ℕ, (c : ℝ) = denominator a r.den n * tail a n := by
  have aux (k : ℕ) : ∃ c : ℤ, (c : ℝ) = denominator a r.den k * tail a k := by
    induction k with
    | zero =>
      refine ⟨r.num, ?_⟩
      simp only [tail, add_zero, denominator, Finset.range_zero, Finset.prod_empty,
        mul_one, hr, Rat.cast_def]
      have hp : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
      field_simp
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨(a k : ℤ) * c - denominator a r.den k, ?_⟩
      push_cast
      rw [hc, h.tail_step k, denominator_succ, Nat.cast_mul]
      have hp := h.pos_real k
      field_simp
      ring
  obtain ⟨c, hc⟩ := aux n
  have hpos : (0 : ℝ) < (c : ℝ) := by
    rw [hc]
    exact mul_pos (by exact_mod_cast h.denominator_pos r.den r.den_pos n) (h.tail_pos n)
  have hc' : 0 ≤ c := by exact_mod_cast hpos.le
  exact ⟨c.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hc', hc]⟩


theorem tail_ratio :
    Tendsto (fun n => (a n : ℝ) * tail a (n+1) / tail a n) atTop (𝓝 1) := by
  have hh := (h.inverse_ratio.mul (h.tail_limit.comp (tendsto_add_atTop_nat 1))).div
    h.tail_limit one_ne_zero
  rw [mul_one, div_one] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  have hp := h.pos_real n
  have hq := h.pos_real (n+1)
  have ht := h.tail_pos n
  dsimp
  field_simp

/-- All the arithmetic hypotheses of an orbit follow from the question itself. -/
theorem orbit_for (r : ℚ) (hr : (∑' i, (a i : ℝ)⁻¹) = (r : ℝ)) :
    ∃ s : Orbit a, s.D = denominator a r.den ∧
      ∀ n, (s.C n : ℝ) = s.D n * tail a n := by
  let D := denominator a r.den
  let C (n : ℕ) := (h.tail_integral r hr n).choose
  have hc (n : ℕ) : (C n : ℝ) = D n * tail a n := (h.tail_integral r hr n).choose_spec
  have hd (n : ℕ) : D (n+1) = a n * D n := denominator_succ a r.den n
  have pd (n : ℕ) : (0 : ℝ) < D n := by
    exact_mod_cast h.denominator_pos r.den r.den_pos n
  have pc (n : ℕ) : (0 : ℝ) < C n := by rw [hc]; exact mul_pos (pd n) (h.tail_pos n)
  have sc (n : ℕ) : C (n+1) + D n = a n * C n := by
    have e : (C (n+1) : ℝ) + D n = a n * (C n : ℝ) := by
      rw [hc, hc, hd, Nat.cast_mul, h.tail_step n]
      have hp := h.pos_real n
      field_simp
      ring
    exact_mod_cast e
  have cr : Tendsto (fun n => (C (n+1) : ℝ) / C n) atTop (𝓝 1) := by
    refine h.tail_ratio.congr' (Eventually.of_forall fun n => ?_)
    change _ = (C (n+1) : ℝ) / C n
    rw [hc, hc, hd, Nat.cast_mul]
    have hdp := pd n
    have htp := h.tail_pos n
    field_simp
  have sm (k : ℕ) :
      ∀ᶠ n in atTop, (k : ℤ) * |(C (n+1) : ℤ) - C n| < C n := by
    have te := (cr.sub (tendsto_const_nhds (x := (1:ℝ)))).abs.const_mul (k : ℝ)
    rw [sub_self, abs_zero, mul_zero] at te
    filter_upwards [te.eventually_lt_const zero_lt_one] with n hn
    change (k : ℝ) * |(C (n+1) : ℝ) / C n - 1| < 1 at hn
    have hp := pc n
    rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, ← mul_div_assoc,
      div_lt_iff₀ hp, one_mul] at hn
    exact_mod_cast hn
  let s : Orbit a := ⟨C, D, fun n => by exact_mod_cast pc n,
      h.denominator_pos r.den r.den_pos, sc, hd, sm⟩
  exact ⟨s, rfl, hc⟩

theorem exists_orbit :
    ∃ (s : Orbit a) (q : ℕ), 0 < q ∧ s.D = denominator a q ∧
      ∀ n, (s.C n : ℝ) = s.D n * tail a n := by
  obtain ⟨r, hr⟩ := h.rational
  obtain ⟨s,hd,hc⟩ := h.orbit_for r hr
  exact ⟨s, r.den, r.den_pos, hd, hc⟩

end Hypotheses
end Erdos243
