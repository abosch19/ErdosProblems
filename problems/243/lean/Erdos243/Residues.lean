module

public import Erdos243.Crossings
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Bounded solutions of the linear congruence

Write h(n) = C(n+1) - C(n). Its evolution is quadratic in the multiplier.
Squaring any bounded linear solution z gives the same evolution modulo
C(n+1). The small relative jumps make the determinant vanish in the integers.
-/

@[expose] public section

open Filter

namespace Erdos243.Orbit

variable {a : ℕ → ℕ} (s : Orbit a) {z : ℕ → ℤ}

/-- The congruence z(n+1) ≡ a(n) z(n) mod C(n+1), on a tail. -/
def LinearResidue (z : ℕ → ℤ) : Prop :=
  ∀ᶠ n in atTop, (s.C (n+1) : ℤ) ∣ (a n : ℤ) * z n - z (n+1)

theorem residue_determinant (hz : s.LinearResidue z) :
    ∀ᶠ n in atTop, (s.C (n+1) : ℤ) ∣
      z n ^ 2 * s.jump (n+1) - z (n+1) ^ 2 * s.jump n := by
  filter_upwards [hz] with n hn
  obtain ⟨k, hk⟩ := hn
  refine ⟨k * ((a n : ℤ) * z n + z (n+1)) * s.jump n -
    z n ^ 2 * ((a n : ℤ)^2 - a n + 1 - a (n+1)), ?_⟩
  rw [s.jump_identity n]
  linear_combination ((a n : ℤ) * z n + z (n+1)) * s.jump n * hk

/-- An upper bound for both signed products turns the congruence into equality. -/
theorem exact_of_small_residue (hz : s.LinearResidue z)
    (ht : ∀ᶠ n in atTop, z n ^ 2 * |s.jump (n+1)| + z (n+1) ^ 2 * |s.jump n|
      < (s.C (n+1) : ℤ)) :
    ∀ᶠ n in atTop, z n ^ 2 * s.jump (n+1) = z (n+1) ^ 2 * s.jump n := by
  filter_upwards [s.residue_determinant hz, ht] with n hd hn
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  have hh := abs_sub (z n ^ 2 * s.jump (n+1)) (z (n+1) ^ 2 * s.jump n)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (z n)),
    abs_of_nonneg (sq_nonneg (z (n+1)))] at hh
  have hlt := hh.trans_lt hn
  rw [Int.abs_eq_natAbs] at hlt
  omega

/-- A bounded sequence u with small modular determinants has exactly zero
determinants on a tail. This form also applies to determinants of rational slopes. -/
theorem exact_of_bounded_determinants {u : ℕ → ℤ}
    (hd : ∀ᶠ n in atTop, (s.C (n+1) : ℤ) ∣
      u n * s.jump (n+1) - u (n+1) * s.jump n) {B : ℕ}
    (hb : ∀ᶠ n in atTop, |u n| ≤ (B : ℤ)) :
    ∀ᶠ n in atTop, u n * s.jump (n+1) = u (n+1) * s.jump n := by
  have hsm := s.small (4*B + 1)
  filter_upwards [hd, hb, (tendsto_add_atTop_nat 1).eventually hb, hsm,
    (tendsto_add_atTop_nat 1).eventually hsm] with n hdv hb0 hb1 hs hs1
  change |u (n+1)| ≤ (B : ℤ) at hb1
  change ((↑(4*B + 1 : ℕ)) : ℤ) * |s.jump n| < s.C n at hs
  change ((↑(4*B + 1 : ℕ)) : ℤ) * |s.jump (n+1)| < s.C (n+1) at hs1
  push_cast at hs hs1
  have hc : (s.C n : ℤ) - s.C (n+1) ≤ |s.jump n| := by
    simpa [jump] using neg_le_abs (s.jump n)
  have he := mul_le_mul_of_nonneg_right hb0 (abs_nonneg (s.jump (n+1)))
  have he1 := mul_le_mul_of_nonneg_right hb1 (abs_nonneg (s.jump n))
  have hh := abs_sub (u n * s.jump (n+1)) (u (n+1) * s.jump n)
  rw [abs_mul, abs_mul] at hh
  have ht : |u n * s.jump (n+1) - u (n+1) * s.jump n| < (s.C (n+1) : ℤ) := by
    linarith [abs_nonneg (s.jump (n+1)), Int.natCast_nonneg (s.C (n+1))]
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdv
  rw [Int.abs_eq_natAbs] at ht
  omega

/-- Any bounded nontrivial proportional sequence bounds the jumps themselves. -/
theorem sylvester_of_proportional (ha : StrictMono a) {u : ℕ → ℤ}
    (heq : ∀ᶠ n in atTop, u n * s.jump (n+1) = u (n+1) * s.jump n)
    {B : ℕ} (hb : ∀ᶠ n in atTop, |u n| ≤ (B : ℤ)) (hf : ∃ᶠ n in atTop, u n ≠ 0) :
    Sylvester a := by
  by_contra hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (heq.and (s.eventually_ne_zero hu))
  obtain ⟨i, hi, hzi⟩ := frequently_atTop.mp hf N
  have prop (n : ℕ) (hn : i ≤ n) :
      u i * s.jump n = u n * s.jump i := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      obtain ⟨he, hne⟩ := hN k (by omega)
      apply mul_left_cancel₀ hne
      linear_combination s.jump (k+1) * ih + s.jump i * he
  apply hu
  apply s.sylvester_of_bounded_rises ha (H := B * (s.jump i).natAbs)
  filter_upwards [hb, eventually_ge_atTop i] with n hn hni
  have eq := congrArg Int.natAbs (prop n hni)
  simp only [Int.natAbs_mul] at eq
  have bound : (s.jump n).natAbs ≤ B * (s.jump i).natAbs := by
    rw [Int.abs_eq_natAbs] at hn
    have le : (u n).natAbs ≤ B := by omega
    calc
      _ ≤ (u i).natAbs * (s.jump n).natAbs :=
        Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hzi)
      _ = (u n).natAbs * (s.jump i).natAbs := eq
      _ ≤ _ := Nat.mul_le_mul_right _ le
  unfold jump at bound ⊢
  omega

theorem bounded_squares {B : ℕ} (hb : ∀ᶠ n in atTop, |z n| ≤ (B : ℤ)) :
    ∀ᶠ n in atTop, |z n ^ 2| ≤ ((B ^ 2 : ℕ) : ℤ) := by
  filter_upwards [hb] with n hn
  rw [abs_of_nonneg (sq_nonneg _), Nat.cast_pow]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hn 2

theorem exact_of_bounded_residue (hz : s.LinearResidue z) {B : ℕ}
    (hb : ∀ᶠ n in atTop, |z n| ≤ (B : ℤ)) :
    ∀ᶠ n in atTop, z n ^ 2 * s.jump (n+1) = z (n+1) ^ 2 * s.jump n :=
  s.exact_of_bounded_determinants (u := fun n => z n ^ 2)
    (s.residue_determinant hz) (bounded_squares hb)

/-- A nonzero bounded solution of the linear congruence forces the recurrence. -/
theorem sylvester_of_bounded_residue (ha : StrictMono a) (hz : s.LinearResidue z)
    {B : ℕ} (hb : ∀ᶠ n in atTop, |z n| ≤ (B : ℤ)) (hf : ∃ᶠ n in atTop, z n ≠ 0) :
    Sylvester a := by
  apply s.sylvester_of_proportional ha (u := fun n => z n ^ 2)
    (s.exact_of_bounded_residue hz hb) (bounded_squares hb)
  exact hf.mono fun _ hn => pow_ne_zero 2 hn

end Erdos243.Orbit
