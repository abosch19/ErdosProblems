module

public import Erdos243.Powers
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# An unconditional irrationality theorem for ceiling weights

For any positive rational exponent γ we use B(n) = ceil((a(n)+1)/W(n)^γ).
After multiplication by a bounded integer sequence, the weighted sum is
rational exactly when that sequence is eventually zero.
-/

@[expose] public section

open Filter Topology
noncomputable section

namespace Erdos243

variable {a : ℕ → ℕ} {c : ℕ → ℤ}

/-- The shift by one is inside the ceiling. -/
def ceilingWeight (a : ℕ → ℕ) (γ : ℝ) (n : ℕ) : ℤ :=
  ⌈((a n : ℝ) + 1) * (scale a n)⁻¹ ^ γ⌉

def ceilingSeries (a : ℕ → ℕ) (γ : ℝ) (c : ℕ → ℤ) (n : ℕ) : ℝ :=
  weighted a (fun i => c i * ceilingWeight a γ i) n

namespace Hypotheses
variable (h : Hypotheses a)
include h

theorem ceiling_limit (γ : ℝ) :
    Tendsto (fun n => ((a n : ℝ)+1) * ((a n : ℝ) * tail a n)^γ - a n)
      atTop (𝓝 (1+γ)) := by
  let u := fun n => (a n : ℝ) * tail a n - 1
  have he (n : ℕ) : u n = (a n : ℝ) * tail a (n+1) := by
    unfold u
    rw [h.tail_step n, mul_add, mul_inv_cancel₀ (h.pos_real n).ne']
    ring
  have hp (n : ℕ) : 0 < u n := by rw [he]; exact mul_pos (h.pos_real n) (h.tail_pos _)
  have hz : Tendsto u atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hp⟩
    simpa only [u, sub_self] using h.tail_limit.sub_const 1
  have h1 : Tendsto (fun n => (a n : ℝ) * u n) atTop (𝓝 1) := by
    have hh := h.inverse_ratio.mul (h.tail_limit.comp (tendsto_add_atTop_nat 1))
    rw [mul_one] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    change (a n : ℝ)^2 / a (n+1) * ((a (n+1) : ℝ) * tail a (n+1)) = (a n : ℝ) * u n
    rw [he]
    have hn := h.pos_real (n+1)
    field_simp
  have hd := (Real.hasDerivAt_rpow_const (x := 1) (p := γ)
    (Or.inl one_ne_zero)).tendsto_slope_zero_right.comp hz
  have ht := (h.tail_limit.rpow_const (p := γ) (Or.inl one_ne_zero)).add (h1.mul hd)
  rw [Real.one_rpow, Real.one_rpow, mul_one, one_mul] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change ((a n : ℝ) * tail a n)^γ + (a n : ℝ) * u n *
    ((u n)⁻¹ • ((1 + u n)^γ - (1:ℝ))) = _
  rw [smul_eq_mul, show 1+u n = (a n : ℝ) * tail a n by unfold u; ring]
  have hu := hp n
  field_simp
  ring

theorem ceiling_estimate (s : Orbit a) {q : ℕ} (hq : 0 < q)
    (hd : s.D = denominator a q) (hc : ∀ n, (s.C n : ℝ) = s.D n * tail a n)
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n in atTop,
      ((a n : ℝ) + (1+γ/2)) * ((q : ℝ)/s.C n)^γ ≤ (ceilingWeight a γ n : ℝ) ∧
      |(ceilingWeight a γ n : ℝ) - a n * ((q : ℝ)/s.C n)^γ| ≤
        (2+γ) * (q : ℝ)^γ + 1 := by
  filter_upwards [(h.ceiling_limit γ).eventually_const_le
    (show 1+γ/2 < 1+γ by linarith), (h.ceiling_limit γ).eventually_le_const
      (show 1+γ < 2+γ by linarith)] with n hl hu
  let F := ((q : ℝ)/s.C n)^γ
  have hcp : (1:ℝ) ≤ s.C n := by exact_mod_cast s.posC _
  have hcn : (0:ℝ) < s.C n := by linarith
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hf : 0 < F := Real.rpow_pos_of_pos (div_pos hq' hcn) _
  have hf' : F ≤ (q : ℝ)^γ :=
    Real.rpow_le_rpow (by positivity) (div_le_self hq'.le hcp) hγ.le
  have he : (scale a n)⁻¹ = (q : ℝ)/s.C n * ((a n : ℝ) * tail a n) := by
    have hD : s.D n = q * denominator a 1 n := by simp [hd, denominator]
    have hP : (0 : ℝ) < denominator a 1 n := by exact_mod_cast h.denominator_pos 1 one_pos n
    have ht := h.tail_pos n
    rw [scale, hc, hD, Nat.cast_mul]
    field_simp
  have hb : ceilingWeight a γ n =
      ⌈((a n : ℝ)+1) * ((a n : ℝ) * tail a n)^γ * F⌉ := by
    have hp := h.tail_pos n
    rw [ceilingWeight, he, Real.mul_rpow (by positivity) (by positivity), mul_comm
      (((q : ℝ)/s.C n)^γ), ← mul_assoc]
  rw [hb]
  change ((a n : ℝ) + (1+γ/2)) * F ≤ _ ∧ |(_ : ℝ) - a n * F| ≤ _
  have hi := Int.le_ceil (((a n : ℝ)+1) * ((a n : ℝ) * tail a n)^γ * F)
  have hi' := Int.ceil_lt_add_one (((a n : ℝ)+1) * ((a n : ℝ) * tail a n)^γ * F)
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl hf.le]
  · rw [abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_right hl hf.le,
        mul_pos hγ hf, mul_pos (by linarith : 0 < 2+γ) (hf.trans_le hf')]
    · linarith [mul_le_mul_of_nonneg_right hu hf.le,
        mul_le_mul_of_nonneg_left hf' (show 0 ≤ 2+γ by linarith)]

theorem ceiling_bounds (s : Orbit a) {q : ℕ} (hq : 0 < q)
    (hd : s.D = denominator a q) (hc : ∀ n, (s.C n : ℝ) = s.D n * tail a n)
    {γ : ℝ} (hγ : 0 < γ) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᶠ n in atTop, |(c n : ℝ)| ≤ K) :
    ∃ B M : ℝ, 0 ≤ B ∧ 0 ≤ M ∧ ∀ᶠ n in atTop,
      let f := (c n : ℝ) * ((q : ℝ)/s.C n)^γ
      let w := c n * ceilingWeight a γ n
      |f| ≤ B ∧ |(w : ℝ) - a n * f| ≤ M ∧
        ((a n : ℝ)+(1+γ/2)) * |f| ≤ |(w : ℝ)| ∧
        |slope a (fun i => c i * ceilingWeight a γ i) n| ≤ M+B ∧
        0 < ceilingWeight a γ n := by
  let L : ℝ := (2+γ) * (q : ℝ)^γ + 1
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨K * (q : ℝ)^γ, K * L, by positivity, by positivity, ?_⟩
  filter_upwards [h.ceiling_estimate s hq hd hc hγ,hb] with n he hn
  obtain ⟨hl,hu⟩ := he
  let F := ((q : ℝ)/s.C n)^γ
  have h1 : (1:ℝ) ≤ s.C n := by exact_mod_cast s.posC _
  have hp : (0:ℝ) < s.C n := by linarith
  have hf : 0 < F := Real.rpow_pos_of_pos (by positivity) _
  have ha := h.pos_real n
  have h2 : (1:ℝ) ≤ a n := by exact_mod_cast h.pos _
  have hf' : F ≤ (q : ℝ)^γ :=
    Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) h1) hγ.le
  let w := c n * ceilingWeight a γ n
  have hw : (0 : ℝ) < ceilingWeight a γ n :=
    lt_of_lt_of_le (mul_pos (by positivity) hf) hl
  have hbf : |(c n : ℝ) * F| ≤ K * (q : ℝ)^γ := by
    rw [abs_mul, abs_of_pos hf]
    exact mul_le_mul hn hf' hf.le hK
  have hbw : |(w : ℝ) - a n * ((c n : ℝ) * F)| ≤ K * L := by
    unfold w
    rw [Int.cast_mul, mul_left_comm (a n : ℝ), ← mul_sub, abs_mul]
    exact mul_le_mul hn hu (abs_nonneg _) hK
  refine ⟨hbf,hbw,?_,?_,by exact_mod_cast hw⟩
  · rw [Int.cast_mul, abs_mul, abs_mul, abs_of_pos hw, abs_of_pos hf, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  · change |(w : ℝ) / a n| ≤ _
    have hdiff : |(w : ℝ) / a n - (c n : ℝ) * F| ≤ K * L := by
      rw [div_sub' ha.ne', abs_div, abs_of_pos ha]
      exact (div_le_div_of_nonneg_right hbw ha.le).trans (div_le_self (by positivity) h2)
    linarith [abs_sub_abs_le_abs_sub ((w : ℝ) / a n) ((c n : ℝ) * F)]

theorem ceiling_summable {γ : ℝ} (hγ : 0 < γ)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᶠ n in atTop, |(c n : ℝ)| ≤ K) :
    Summable (fun n => ‖ceilingSeries a γ c n‖) := by
  obtain ⟨s,q,hq,hd,hc⟩ := h.exists_orbit
  obtain ⟨B,M,_,_,hest⟩ := h.ceiling_bounds s hq hd hc hγ hK hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hest.and (h.weighted_factor (L := 2) (by norm_num)))
  exact (h.bounded_slope_tail (m := N) (fun n hn => (hN n hn).2)
    (fun n hn => (hN n hn).1.2.2.2.1)).1

/-- This classification uses only the original hypotheses. No recurrence
or additional bound on the growth of the numerators is assumed. -/
theorem ceiling_rational_iff {k t : ℕ} (hk : 0 < k) (ht : 0 < t)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᶠ n in atTop, |(c n : ℝ)| ≤ K) :
    (∃ y : ℚ, (∑' i, ceilingSeries a ((k:ℝ)/t) c i) = (y : ℝ)) ↔
      ∀ᶠ n in atTop, c n = 0 := by
  let γ := (k:ℝ)/t
  have hγ : 0 < γ := by unfold γ; positivity
  let b := fun n => c n * ceilingWeight a γ n
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨s,q,hq,hd,hc⟩ := h.exists_orbit
    obtain ⟨B,M,hB,hM,hest⟩ := h.ceiling_bounds s hq hd hc hγ hK hb
    let f := fun n => (c n : ℝ) * ((q : ℝ)/s.C n)^γ
    have hint : ∀ᶠ n in atTop, ∃ d : ℤ, (s.C n : ℝ)^k * (f n)^t = d := by
      refine Eventually.of_forall fun n => ⟨c n ^ t * (q : ℤ)^k, ?_⟩
      have hp : (0:ℝ) < s.C n := by exact_mod_cast s.posC n
      have ht' : (0:ℝ) < t := by exact_mod_cast ht
      unfold f
      push_cast
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
        show γ * t = k by unfold γ; field_simp, Real.rpow_natCast, div_pow]
      field_simp
    have hz : ∀ᶠ n in atTop, b n = 0 :=
      h.finite_support_of_power_gap s hc (f := f) (b := b) hB hM
        (show 1 < 1+γ/2 by linarith)
        (hest.mono fun _ he => he.1) (hest.mono fun _ he => he.2.1)
        (hest.mono fun _ he => he.2.2.1) k ht hint (y := y) hy
    filter_upwards [hz,hest] with n hn he
    exact (mul_eq_zero.mp hn).resolve_right he.2.2.2.2.ne'
  · intro hc
    obtain ⟨N,hN⟩ := eventually_atTop.mp hc
    obtain ⟨p,hp⟩ := h.rational_prefix b N
    refine ⟨p, ?_⟩
    change (∑' i, weighted a b i) = _
    rw [tsum_eq_sum (s := Finset.range N) _]
    · exact hp
    · intro i hi
      have hn : N ≤ i := by simpa using hi
      simp [weighted,b,hN i hn]

end Hypotheses
end Erdos243
