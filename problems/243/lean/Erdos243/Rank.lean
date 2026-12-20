module

public import Erdos243.State
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A determinant bound for several integer residues

Rows may remain dependent for arbitrarily many steps. We use a nonzero
minor of minimal index sum on each tail, with no bound on its gaps.
-/

@[expose] public section

open Filter
noncomputable section

namespace Erdos243

variable {r : ℕ} {a : ℕ → ℕ}

/-- A full-rank minor exists arbitrarily far along the sequence of rows. -/
def TailIndependent (z : Fin r → ℕ → ℤ) : Prop :=
  ∀ m : ℕ, ∃ t : Fin r → ℕ, (∀ i, m ≤ t i) ∧
    (Matrix.of fun i j => z j (t i)).det ≠ 0

namespace Minor

def rows (z : Fin r → ℕ → ℤ) (t : Fin r → ℕ) : Fin r → Fin r → ℤ :=
  fun i j => z j (t i)

def volume (M : Fin r → Fin r → ℤ) : ℤ := Matrix.detRowAlternating M

theorem volume_add (M N : Fin r → Fin r → ℤ) :
    volume (M + N) = ∑ s : Finset (Fin r), volume (s.piecewise M N) :=
  Matrix.detRowAlternating.map_add_univ M N

theorem volume_scale (c : Fin r → ℤ) (M : Fin r → Fin r → ℤ) :
    volume (fun i => c i • M i) = (∏ i, c i) * volume M :=
  Matrix.detRowAlternating.map_smul_univ c M

theorem volume_select (z : Fin r → ℕ → ℤ) (s : Finset (Fin r))
    (p q : Fin r → ℕ) (u v : Fin r → ℤ) :
    volume (s.piecewise (fun i => u i • rows z p i) (fun i => v i • rows z q i)) =
      (∏ i, s.piecewise u v i) * volume (rows z (s.piecewise p q)) := by
  rw [← volume_scale]
  congr 1
  funext i j
  by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, rows]

theorem first_minor (z : Fin r → ℕ → ℤ) (hi : TailIndependent z) (m : ℕ) :
    ∃ t : Fin r → ℕ, (∀ i, m ≤ t i) ∧ volume (rows z t) ≠ 0 ∧
      ∀ p : Fin r → ℕ, (∀ i, m ≤ p i) → (∑ i, p i) < ∑ i, t i →
        volume (rows z p) = 0 := by
  let S := {t : Fin r → ℕ | (∀ i, m ≤ t i) ∧ volume (rows z t) ≠ 0}
  have hS : S.Nonempty := hi m
  obtain ⟨t, ⟨ht, hv⟩, hmin⟩ :=
    (measure (fun t : Fin r → ℕ => ∑ i, t i)).wf.has_min S hS
  exact ⟨t, ht, hv, fun p hp hlt => by_contra fun hn => hmin p ⟨hp, hn⟩ hlt⟩

/-- Subtracting a multiple of the preceding row in each position after
the initial point preserves the chosen minor, by minimality. -/
theorem first_eliminate {z : Fin r → ℕ → ℤ} {m : ℕ} {t : Fin r → ℕ}
    (ht : ∀ i, m ≤ t i)
    (hmin : ∀ p : Fin r → ℕ, (∀ i, m ≤ p i) → (∑ i, p i) < ∑ i, t i →
      volume (rows z p) = 0) (u : Fin r → ℤ) (hu : ∀ i, t i = m → u i = 0) :
    volume ((fun i => u i • rows z (fun k => t k - 1) i) + rows z t) =
      volume (rows z t) := by
  let p := fun i => t i - 1
  rw [volume_add, Finset.sum_eq_single ∅]
  · simp
  · intro s _ hne
    have heq := volume_select z s p t u (fun _ => 1)
    simp only [one_smul] at heq
    rw [heq]
    by_cases h : ∃ i ∈ s, t i = m
    · obtain ⟨i,hi,he⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hu i he]), zero_mul]
    apply mul_eq_zero_of_right
    apply hmin
    · intro i
      have hh := ht i
      by_cases hi : i ∈ s
      · have hn : t i ≠ m := fun e => h ⟨i,hi,e⟩
        simp only [Finset.piecewise, ite_eq_left hi, p]
        omega
      · simpa [hi] using hh
    · apply Finset.sum_lt_sum
      · intro i _
        by_cases hi : i ∈ s <;> simp [hi, p]
      obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp hne
      refine ⟨i, Finset.mem_univ i, ?_⟩
      have hh := ht i
      have hn : t i ≠ m := fun e => h ⟨i,hi,e⟩
      simp only [Finset.piecewise, ite_eq_left hi, p]
      omega
  · simp


theorem volume_dvd {M : Fin r → Fin r → ℤ} {c : Fin r → ℤ}
    (hd : ∀ i j, c i ∣ M i j) : (∏ i, c i) ∣ volume M := by
  choose v hv using hd
  have he : M = fun i => c i • v i := by
    funext i j
    rw [Pi.smul_apply, smul_eq_mul, hv i j]
  exact ⟨volume v, by rw [he, volume_scale]⟩

theorem first_lower {z : Fin r → ℕ → ℤ} (s : Orbit a) (hi : TailIndependent z) (m : ℕ)
    (hstep : ∀ n ≥ m, ∀ j, (s.C (n+1) : ℤ) ∣ (a n : ℤ) * z j n - z j (n+1)) :
    ∃ t : Fin r → ℕ, (∀ i, m ≤ t i) ∧
      (∏ i, (s.C (t i) : ℤ)) ≤ (s.C m : ℤ) * |volume (rows z t)| := by
  obtain ⟨t, ht, hv, hmin⟩ := first_minor z hi m
  let c : Fin r → ℤ := fun i => if t i = m then 1 else s.C (t i)
  let d : Fin r → ℤ := fun i => if t i = m then s.C m else 1
  let u : Fin r → ℤ := fun i => if t i = m then 0 else -(a (t i - 1) : ℤ)
  have he := first_eliminate ht hmin u (fun i e => by simp [u,e])
  have hdvd : (∏ i, c i) ∣ volume (rows z t) := by
    rw [← he]
    apply volume_dvd
    intro i j
    by_cases h : t i = m
    · simp [c,h]
    have hn := ht i
    have hh := dvd_neg.mpr (hstep (t i - 1) (by omega) j)
    rw [show t i - 1 + 1 = t i by omega] at hh
    simp only [c, u, ite_eq_right h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rows,
      neg_mul]
    rw [neg_sub, sub_eq_add_neg, add_comm] at hh
    exact hh
  have hd : (∏ i, d i) ≤ (s.C m : ℤ) := by
    by_cases ex : ∃ i, t i = m
    · obtain ⟨i,hi'⟩ := ex
      rw [Finset.prod_eq_single i]
      · simp [d,hi']
      · intro j _ hji
        have hne : t j ≠ m := by
          intro h
          apply hv
          apply Matrix.detRowAlternating.map_eq_zero_of_eq (i := j) (j := i) _ _ hji
          funext k
          simp [rows,h,hi']
        simp [d,hne]
      · simp
    · have hne : ∀ i, t i ≠ m := not_exists.mp ex
      simp only [d, ite_eq_right (hne _), Finset.prod_const_one]
      exact_mod_cast s.posC m
  have hc : (∏ i, c i) ≤ |volume (rows z t)| :=
    Int.le_of_dvd (abs_pos.mpr hv) ((dvd_abs _ _).mpr hdvd)
  refine ⟨t, ht, ?_⟩
  have hprod : (∏ i, (s.C (t i) : ℤ)) = (∏ i, d i) * ∏ i, c i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : t i = m <;> simp [h,c,d]
  rw [hprod]
  refine mul_le_mul hd hc ?_ (Int.natCast_nonneg _)
  apply Finset.prod_nonneg
  intro i _
  unfold c
  split <;> omega

theorem volume_upper {M : Fin r → Fin r → ℤ} {c v : Fin r → ℝ}
    (h : ∀ i j, |(M i j : ℝ)| ≤ c i * v j) :
    |(volume M : ℝ)| ≤ (r.factorial : ℝ) * ((∏ i, c i) * ∏ j, v j) := by
  let f := fun σ : Equiv.Perm (Fin r) =>
    Equiv.Perm.sign σ • ∏ i, M (σ i) i
  have he : volume M = ∑ σ, f σ := Matrix.det_apply (Matrix.of M)
  rw [he, Int.cast_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have hc : (∑ _σ : Equiv.Perm (Fin r), ((∏ i, c i) * ∏ j, v j)) =
      (r.factorial : ℝ) * ((∏ i, c i) * ∏ j, v j) := by
    simp [Fintype.card_perm]
  rw [← hc]
  apply Finset.sum_le_sum
  intro σ _
  have hab : |(f σ : ℝ)| = ∏ i, |(M (σ i) i : ℝ)| := by
    unfold f
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simp [hs, Finset.abs_prod]
  rw [hab, ← Equiv.prod_comp σ c, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => h (σ i) i)

end Minor

/-- A simultaneous family of small linear residues must lose rank.
The bound holds for every tail on which the congruences and estimates hold. -/
theorem Orbit.residue_rank_bound (s : Orbit a) {z : Fin r → ℕ → ℤ}
    (hi : TailIndependent z) (m : ℕ)
    (hstep : ∀ n ≥ m, ∀ j, (s.C (n+1) : ℤ) ∣ (a n : ℤ) * z j n - z j (n+1))
    {v : Fin r → ℝ} (hb : ∀ n ≥ m, ∀ j, |(z j n : ℝ)| ≤ s.C n * v j) :
    1 ≤ (s.C m : ℝ) * r.factorial * ∏ j, v j := by
  obtain ⟨t, ht, hlow⟩ := Minor.first_lower s hi m hstep
  have hlow' : (∏ i, (s.C (t i) : ℝ)) ≤
      (s.C m : ℝ) * |(Minor.volume (Minor.rows z t) : ℝ)| := by exact_mod_cast hlow
  have hu := Minor.volume_upper (M := Minor.rows z t) (c := fun i => s.C (t i))
    (v := v) (fun i j => hb (t i) (ht i) j)
  have hp : (0 : ℝ) < ∏ i, (s.C (t i) : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast s.posC _
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  refine hlow'.trans ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_)
  exact le_of_eq (by ring)

/-- Independence passes from the weighted differences to the original rows. -/
theorem Orbit.residue_independent (s : Orbit a) {z b : Fin r → ℕ → ℤ}
    (hi : TailIndependent b) {v : Fin r → ℕ} (hv : ∀ j, 0 < v j)
    (hstep : ∀ j n, z j (n+1) = (a n : ℤ) * z j n - v j * b j n * s.C (n+1)) :
    TailIndependent z := by
  intro m
  obtain ⟨t, ht, ht'⟩ := hi m
  let p := fun i => t i + 1
  let u := fun i => (a (t i) : ℤ)
  let w := fun _ : Fin r => (-1 : ℤ)
  let f := fun i => u i • Minor.rows z t i
  let g := fun i => w i • Minor.rows z p i
  let B := Matrix.of fun i j => b j (t i)
  let V := Matrix.of fun i j => (v j : ℤ) * B i j
  have he : Minor.volume (f+g) =
      (∏ i, (s.C (p i) : ℤ)) * ((∏ j, (v j : ℤ)) * B.det) := by
    have hh : f+g = fun i => (s.C (p i) : ℤ) • V i := by
      funext i j
      simp only [Pi.add_apply, f, g, Pi.smul_apply, smul_eq_mul, Minor.rows, u, p, w,
        V, B, Matrix.of_apply, hstep]
      ring
    rw [hh]
    refine (Minor.volume_scale (fun i => (s.C (p i) : ℤ)) (fun i => V i)).trans ?_
    exact congrArg ((∏ i, (s.C (p i) : ℤ)) * ·) (Matrix.det_mul_row (fun j => (v j : ℤ)) B)
  have hn : Minor.volume (f+g) ≠ 0 := by
    rw [he]
    have hC : ∀ i, (s.C (p i) : ℤ) ≠ 0 := fun i => by exact_mod_cast (s.posC _).ne'
    have hV : ∀ j, (v j : ℤ) ≠ 0 := fun j => by exact_mod_cast (hv j).ne'
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hC i))
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => hV j)) ht')
  rw [Minor.volume_add] at hn
  by_contra hf
  apply hn
  apply Finset.sum_eq_zero
  intro S _
  rw [show Minor.volume (S.piecewise f g) = _ from Minor.volume_select z S t p u w]
  apply mul_eq_zero_of_right
  by_contra hne
  refine hf ⟨S.piecewise t p, ?_, hne⟩
  intro i
  by_cases h : i ∈ S
  · simpa [h] using ht i
  · simpa [h,p] using (ht i).trans (Nat.le_succ (t i))

end Erdos243
