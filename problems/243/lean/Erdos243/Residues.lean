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

theorem exact_of_bounded_residue (hz : s.LinearResidue z) {B : ℕ}
    (hb : ∀ᶠ n in atTop, |z n| ≤ (B : ℤ)) :
    ∀ᶠ n in atTop, z n ^ 2 * s.jump (n+1) = z (n+1) ^ 2 * s.jump n := by
  apply s.exact_of_small_residue hz
  have hsm := s.small (4*B^2 + 1)
  filter_upwards [hb, (tendsto_add_atTop_nat 1).eventually hb, hsm,
    (tendsto_add_atTop_nat 1).eventually hsm] with n hn hn1 hs hs1
  change |z (n+1)| ≤ (B : ℤ) at hn1
  change ((↑(4*B^2 + 1 : ℕ)) : ℤ) * |s.jump n| < s.C n at hs
  change ((↑(4*B^2 + 1 : ℕ)) : ℤ) * |s.jump (n+1)| < s.C (n+1) at hs1
  push_cast at hs hs1
  have hb0 : z n ^ 2 ≤ (B : ℤ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hn 2
  have hb1 : z (n+1) ^ 2 ≤ (B : ℤ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hn1 2
  have hc : (s.C n : ℤ) - s.C (n+1) ≤ |s.jump n| := by
    simpa [jump] using neg_le_abs (s.jump n)
  have he := mul_le_mul_of_nonneg_right hb0 (abs_nonneg (s.jump (n+1)))
  have he1 := mul_le_mul_of_nonneg_right hb1 (abs_nonneg (s.jump n))
  linarith [abs_nonneg (s.jump (n+1)), Int.natCast_nonneg (s.C (n+1))]

/-- A nonzero bounded solution of the linear congruence forces the recurrence. -/
theorem sylvester_of_bounded_residue (ha : StrictMono a) (hz : s.LinearResidue z)
    {B : ℕ} (hb : ∀ᶠ n in atTop, |z n| ≤ (B : ℤ)) (hf : ∃ᶠ n in atTop, z n ≠ 0) :
    Sylvester a := by
  by_contra hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((s.exact_of_bounded_residue hz hb).and (s.eventually_ne_zero hu))
  obtain ⟨i, hi, hzi⟩ := frequently_atTop.mp hf N
  have prop (n : ℕ) (hn : i ≤ n) :
      z i ^ 2 * s.jump n = z n ^ 2 * s.jump i := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      obtain ⟨he, hne⟩ := hN k (by omega)
      apply mul_left_cancel₀ hne
      linear_combination s.jump (k+1) * ih + s.jump i * he
  apply hu
  apply s.sylvester_of_bounded_rises ha (H := B ^ 2 * (s.jump i).natAbs)
  filter_upwards [hb, eventually_ge_atTop i] with n hn hni
  have eq := congrArg Int.natAbs (prop n hni)
  simp only [Int.natAbs_mul, Int.natAbs_pow] at eq
  have bound : (s.jump n).natAbs ≤ B ^ 2 * (s.jump i).natAbs := by
    rw [Int.abs_eq_natAbs] at hn
    have le : (z n).natAbs ≤ B := by omega
    calc
      _ ≤ (z i).natAbs^2 * (s.jump n).natAbs :=
        Nat.le_mul_of_pos_left _ (pow_pos (Int.natAbs_pos.mpr hzi) _)
      _ = (z n).natAbs^2 * (s.jump i).natAbs := eq
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _)
  unfold jump at bound ⊢
  omega

end Erdos243.Orbit
