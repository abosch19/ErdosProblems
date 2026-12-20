module

public import Erdos243.Rank
public import Erdos243.Rigidity

/-!
# A product lower bound for rational weighted sums

For independent columns with rational weighted sums, the product of all
tail bounds for the normalized weights is at least a constant times 1/W.
The different columns need not have the same size or rate of decay.
-/

@[expose] public section

open Filter Topology
noncomputable section

namespace Erdos243

variable {a : ℕ → ℕ} {r : ℕ} {b : Fin r → ℕ → ℤ}

/-- Bounds on the normalized weights on the whole tail starting at m. -/
def SlopeBounds (a : ℕ → ℕ) (b : Fin r → ℕ → ℤ) (m : ℕ) (v : Fin r → ℝ) : Prop :=
  ∀ n ≥ m, ∀ j, |slope a (b j) n| ≤ v j

namespace Hypotheses
variable (h : Hypotheses a)
include h

theorem weighted_factor {L : ℝ} (hL : 1 < L) :
    ∀ᶠ n in atTop, (a n : ℝ)^2 * tail a (n+1) ≤ L := by
  have hh := h.inverse_ratio.mul (h.tail_limit.comp (tendsto_add_atTop_nat 1))
  rw [mul_one] at hh
  filter_upwards [hh.eventually_le_const hL] with n hn
  change (a n : ℝ)^2 / a (n+1) * ((a (n+1) : ℝ) * tail a (n+1)) ≤ L at hn
  have hp := h.pos_real (n+1)
  field_simp at hn
  exact hn

theorem bounded_slope_tail {m : ℕ} {v L : ℝ} {w : ℕ → ℤ}
    (hf : ∀ n ≥ m, (a n : ℝ)^2 * tail a (n+1) ≤ L)
    (hv : ∀ n ≥ m, |slope a w n| ≤ v) :
    Summable (fun n => ‖weighted a w n‖) ∧ |weightedTail a w m| ≤ L * v * tail a m := by
  have hv0 := (abs_nonneg _).trans (hv m le_rfl)
  have he (i : ℕ) : ‖weighted a w (i+m)‖ ≤ L * v * (a (i+m) : ℝ)⁻¹ := by
    have hh := hv (i+m) (by omega)
    have hp := h.pos_real (i+m)
    rw [slope, abs_div, abs_of_pos hp, div_le_iff₀ hp] at hh
    rw [Real.norm_eq_abs, weighted, abs_mul, abs_of_pos (h.tail_pos _)]
    apply le_trans (mul_le_mul_of_nonneg_right hh (h.tail_pos _).le)
    field_simp
    linarith [mul_le_mul_of_nonneg_left (hf (i+m) (by omega)) hv0]
  have hs := ((summable_nat_add_iff m).mpr h.summable_reciprocals).mul_left (L * v)
  have hs' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hs
  refine ⟨(summable_nat_add_iff m).mp hs', ?_⟩
  have ht := hs'.tsum_le_tsum he hs
  rw [tsum_mul_left] at ht
  rw [weightedTail, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs').trans ht

theorem scale_upper_factor (s : Orbit a) {q : ℕ} (hd : s.D = denominator a q)
    (hc : ∀ n, (s.C n : ℝ) = s.D n * tail a n) {L : ℝ} (hL : 1 < L) :
    ∀ᶠ n in atTop, (s.C n : ℝ) ≤ L * q * scale a n := by
  filter_upwards [h.tail_limit.eventually_le_const hL] with n hn
  have hp := h.pos_real n
  have hD : s.D n = q * denominator a 1 n := by simp [hd, denominator]
  rw [hc, hD, Nat.cast_mul, scale]
  field_simp
  have hh := mul_le_mul_of_nonneg_left hn
    (show (0:ℝ) ≤ q * (denominator a 1 n : ℝ) by positivity)
  linarith

/-- All denominators in the product inequality are the reduced denominators
of the given rational sums. L can be any real number strictly above one. -/
theorem weight_rank_bound {q : ℚ} (hq : (∑' i, (a i : ℝ)⁻¹) = (q : ℝ))
    (hi : TailIndependent b) {y : Fin r → ℚ}
    (hy : ∀ j, (∑' i, weighted a (b j) i) = (y j : ℝ)) {L : ℝ} (hL : 1 < L) :
    ∀ᶠ m in atTop, ∀ v, SlopeBounds a b m v →
      1 ≤ L * q.den * scale a m * r.factorial * ∏ j, ((y j).den : ℝ) * L * v j := by
  obtain ⟨s,hd,hc⟩ := h.orbit_for q hq
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.weighted_factor hL)
  filter_upwards [eventually_ge_atTop N, h.scale_upper_factor s hd hc hL] with m hm hcm v hv
  have hb (j : Fin r) (n : ℕ) (hn : m ≤ n) :=
    h.bounded_slope_tail (fun i hi => hN i (by omega))
      (w := b j) (m := n) (v := v j) (fun i hi => hv i (by omega) j)
  choose z hz hs using fun j => companion_integers s hc
    (hb j m le_rfl).1.of_norm (hy j)
  have hi' := s.residue_independent hi (fun j => (y j).den_pos) hs
  have hV (j : Fin r) : 0 ≤ v j := (abs_nonneg _).trans (hv m le_rfl j)
  have h0 : 0 < L := by linarith
  apply le_trans (s.residue_rank_bound hi' m _ (v := fun j => ((y j).den : ℝ) * L * v j) _)
  · apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcm (by positivity))
    exact Finset.prod_nonneg (fun j _ => mul_nonneg (by positivity) (hV j))
  · intro n _ j
    rw [hs, sub_sub_cancel]
    exact dvd_mul_left _ _
  · intro n hn j
    rw [hz, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((y j).den : ℝ) * s.D n), hc]
    apply le_trans (mul_le_mul_of_nonneg_left (hb j n hn).2 (by positivity))
    exact le_of_eq (by ring)

theorem scale_escapes (hs : ¬ Sylvester a) : Tendsto (scale a) atTop atTop := by
  obtain ⟨s,q,hq,hd,hc⟩ := h.exists_orbit
  refine tendsto_atTop.mpr ?_
  intro B
  obtain ⟨K,hK⟩ := exists_nat_gt (2 * q * B)
  filter_upwards [h.scale_comparison s hd hc, s.escapes hs K] with n hn hkn
  have he : (K : ℝ) < s.C n := by exact_mod_cast hkn
  exact le_of_mul_le_mul_left ((hK.trans he).le.trans hn) (by positivity)

omit h in
theorem tail_minimum {W : ℕ → ℝ} (hw : Tendsto W atTop atTop) (N : ℕ) :
    ∃ m ≥ N, ∀ n ≥ m, W m ≤ W n := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hw.eventually (eventually_ge_atTop (W N)))
  have hn : N ∈ Finset.Icc N (M+N) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image _ W ⟨N,hn⟩
  have hn' := (Finset.mem_Icc.mp hm).1
  refine ⟨m, hn', ?_⟩
  intro n hnm
  by_cases hh : n ≤ M+N
  · exact hmin n (Finset.mem_Icc.mpr ⟨hn'.trans hnm,hh⟩)
  · exact (hmin N hn).trans (hM n (by omega))

/-- The rates can be different for different columns. The product at height
x must be little-o of 1/x, and individual bounds need only hold eventually. -/
theorem sylvester_of_weight_rank (hi : TailIndependent b)
    {f : Fin r → ℝ → ℝ} (hf : ∀ j, AntitoneOn (f j) (Set.Ioi 0))
    (hdec : Tendsto (fun x => x * ∏ j, f j x) atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, ∀ j, |slope a (b j) n| ≤ f j (scale a n))
    (hrat : ∀ j, ∃ y : ℚ, (∑' i, weighted a (b j) i) = (y : ℝ)) :
    Sylvester a := by
  by_contra hs
  obtain ⟨q,hq⟩ := h.rational
  choose y hy using hrat
  have hlow := h.weight_rank_bound hq hi hy (L := 2) (by norm_num)
  let K := 2 * (q.den : ℝ) * r.factorial * ∏ j, ((y j).den : ℝ) * 2
  have hw := h.scale_escapes hs
  have hlim := (hdec.comp hw).const_mul K
  rw [mul_zero] at hlim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hbound.and (hlow.and
    ((hlim.eventually_lt_const zero_lt_one).and (hw.eventually (eventually_gt_atTop 0)))))
  obtain ⟨m,hm,hmin⟩ := tail_minimum hw N
  obtain ⟨_,hminlow,hu,_⟩ := hN m hm
  let v := fun j => f j (scale a m)
  have hv : SlopeBounds a b m v := by
    intro n hn j
    apply ((hN n (hm.trans hn)).1 j).trans
    exact hf j (hN m hm).2.2.2 (hN n (hm.trans hn)).2.2.2 (hmin n hn)
  have hlo := hminlow v hv
  change K * (scale a m * ∏ j, v j) < 1 at hu
  rw [Finset.prod_mul_distrib] at hlo
  unfold K at hu
  linarith

end Hypotheses
end Erdos243
