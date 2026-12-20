module

public import Erdos243.RankWeights

/-!
# Explicit families in the Sylvester case

A periodic indicator gives an integer weight with telescoping tail.
Taking disjoint even residue classes gives full rank on every tail.
-/

@[expose] public section

open Filter Topology
noncomputable section

namespace Erdos243

variable {a : ℕ → ℕ} {r : ℕ}

def telescopingWeight (a : ℕ → ℕ) (u : ℕ → ℤ) (n : ℕ) : ℤ :=
  (a n : ℤ) * u n - u (n+1)

def pulse (j : Fin r) (n : ℕ) : ℤ := if n % (2*r) = 2*j.val then 1 else 0

def HasRank (a : ℕ → ℕ) (r : ℕ) : Prop :=
  ∃ (b : Fin r → ℕ → ℤ) (f : Fin r → ℝ → ℝ), TailIndependent b ∧
    (∀ j, AntitoneOn (f j) (Set.Ioi 0)) ∧
    Tendsto (fun x => x * ∏ j, f j x) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, ∀ j, |slope a (b j) n| ≤ f j (scale a n)) ∧
    ∀ j, ∃ y : ℚ, (∑' i, weighted a (b j) i) = (y : ℝ)

namespace Hypotheses
variable (h : Hypotheses a)
include h

theorem pulse_independent (r : ℕ) :
    TailIndependent (fun j : Fin r => telescopingWeight a (pulse j)) := by
  intro m
  let t (i : Fin r) := 2*i.val + m*(2*r)
  refine ⟨t, fun i => ?_, ?_⟩
  · have hh := Nat.le_mul_of_pos_right m (show 0 < 2*r by have := i.isLt; omega)
    unfold t
    omega
  · have hh : (Matrix.of fun i j : Fin r => telescopingWeight a (pulse j) (t i)) =
        Matrix.diagonal (fun i => (a (t i) : ℤ)) := by
      ext i j
      have h0 : t i % (2*r) = 2*i.val := by
        unfold t
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have h1 : (t i+1) % (2*r) = 2*i.val + 1 := by
        rw [show t i+1 = (2*i.val+1)+m*(2*r) by unfold t; omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hne : 2*i.val + 1 ≠ 2*j.val := by omega
      have he : 2*i.val = 2*j.val ↔ i = j := by omega
      simp only [Matrix.of_apply, Matrix.diagonal_apply, telescopingWeight, pulse, h0, h1,
        ite_eq_right hne, he]
      split <;> simp
    rw [hh, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (h.pos _).ne')

theorem telescoping_bound {u : ℕ → ℤ} (hu : ∀ i, u i = 0 ∨ u i = 1) (n : ℕ) :
    |slope a (telescopingWeight a u) n| ≤ 1 := by
  have hp := h.pos n
  have hh : |telescopingWeight a u n| ≤ a n := by
    unfold telescopingWeight
    rcases hu n with he | he <;> rcases hu (n+1) with he' | he' <;>
      rw [he, he', abs_le] <;> simp <;> omega
  rw [slope, abs_div, abs_of_pos (h.pos_real n), div_le_iff₀ (h.pos_real n), one_mul]
  exact_mod_cast hh

theorem telescoping_rational (hs : Sylvester a) {u : ℕ → ℤ}
    (hu : ∀ i, u i = 0 ∨ u i = 1) :
    ∃ y : ℚ, (∑' i, weighted a (telescopingWeight a u) i) = (y : ℝ) := by
  let b := telescopingWeight a u
  obtain ⟨s,q,_,hd,hc⟩ := h.exists_orbit
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h.eventually_constant_numerator hs s hd hc).and
    (h.weighted_factor (L := 2) (by norm_num)))
  have hb : Summable (weighted a b) :=
    (h.bounded_slope_tail (m := N) (fun n hn => (hN n hn).2)
      (fun i _ => h.telescoping_bound hu i)).1.of_norm
  have he (n : ℕ) (hn : N ≤ n) : (a n : ℝ) * tail a (n+1) = tail a n := by
    have hz : (s.D (n+1) : ℝ) * tail a (n+1) = (s.D n : ℝ) * tail a n := by
      rw [← hc, ← hc, (hN n hn).1]
    rw [s.stepD, Nat.cast_mul] at hz
    have hp : (0 : ℝ) < s.D n := by exact_mod_cast s.posD n
    apply mul_left_cancel₀ hp.ne'
    linarith
  let f := fun n => weightedTail a b n - (u n : ℝ) * tail a n
  have hf : ∀ᶠ n in atTop, f n = f N := by
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [← ih]
      unfold f
      rw [weighted_tail_step hb k, weighted, ← he k hk]
      unfold b telescopingWeight
      push_cast
      ring
  have ht : Tendsto (fun n => (u n : ℝ) * tail a n) atTop (𝓝 0) := by
    have hz : Tendsto (tail a) atTop (𝓝 0) := tendsto_sum_nat_add fun n => (a n : ℝ)⁻¹
    refine squeeze_zero (fun i => ?_) (fun i => ?_) hz
    · rcases hu i with e | e <;> simp [e, (h.tail_pos i).le]
    · rcases hu i with e | e <;> simp [e, (h.tail_pos i).le]
  have hl : Tendsto f atTop (𝓝 0) := by
    have hwt : Tendsto (weightedTail a b) atTop (𝓝 0) := tendsto_sum_nat_add (weighted a b)
    simpa only [f, sub_zero] using hwt.sub ht
  have hzero : f N = 0 := tendsto_nhds_unique (tendsto_nhds_of_eventually_eq hf) hl
  have htail : (∑' i, weighted a b (i+N)) = (u N : ℝ) * tail a N := sub_eq_zero.mp hzero
  obtain ⟨p,hp⟩ := h.rational_prefix b N
  obtain ⟨t,ht'⟩ := h.rational_tail N
  refine ⟨p + (u N : ℚ) * t, ?_⟩
  change (∑' i, weighted a b i) = _
  rw [← hb.sum_add_tsum_nat_add N, hp, htail, ht']
  push_cast
  rfl

/-- For every positive number of columns the product criterion is equivalent
to the recurrence. The converse uses the displayed periodic indicators. -/
theorem sylvester_iff_hasRank (hr : 0 < r) : Sylvester a ↔ HasRank a r := by
  constructor
  · intro hs
    obtain ⟨B,hB⟩ := product_le_of_sylvester h.increasing hs
    let f := fun x : ℝ => if x ≤ B then (1 : ℝ) else 0
    have hu (j : Fin r) (n : ℕ) : pulse j n = 0 ∨ pulse j n = 1 := by
      unfold pulse
      split <;> simp
    refine ⟨fun j : Fin r => telescopingWeight a (pulse j), fun _ => f,
      h.pulse_independent r, ?_, ?_, ?_, fun j => h.telescoping_rational hs (hu j)⟩
    · intro _ x _ y _ hxy
      simp only [f]
      split <;> split <;> linarith
    · apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_gt_atTop (B : ℝ)] with x hx
      have hh : f x = 0 := by simp [f, not_le.mpr hx]
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hr⟩ : Fin r)) hh, mul_zero]
    · filter_upwards [hB] with n hn j
      have hx : scale a n ≤ B := by
        rw [scale, div_le_iff₀ (h.pos_real n)]
        exact_mod_cast hn
      have hh : f (scale a n) = 1 := ite_eq_left hx
      rw [hh]
      exact h.telescoping_bound (hu j) n
  · rintro ⟨b,f,hi,hf,hdec,hbound,hrat⟩
    exact h.sylvester_of_weight_rank hi hf hdec hbound hrat

end Hypotheses
end Erdos243
