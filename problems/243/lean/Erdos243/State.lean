module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Integral states for Erdős problem 243

The indexing starts at zero. The equations use addition to avoid truncated
subtraction in the natural numbers. Differences are computed in the integers.
-/

@[expose] public section

open Filter

namespace Erdos243

/-- Eventual Sylvester recurrence, in a form that works over the naturals. -/
def Sylvester (a : ℕ → ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, a (n + 1) + a n = a n ^ 2 + 1

/-- The unreduced integer data attached to a rational reciprocal tail. -/
structure Orbit (a : ℕ → ℕ) where
  C : ℕ → ℕ
  D : ℕ → ℕ
  posC : ∀ n, 0 < C n
  posD : ∀ n, 0 < D n
  stepC : ∀ n, C (n + 1) + D n = a n * C n
  stepD : ∀ n, D (n + 1) = a n * D n
  small : ∀ k : ℕ, ∀ᶠ n in atTop,
    (k : ℤ) * |(C (n + 1) : ℤ) - C n| < C n

namespace Orbit

variable {a : ℕ → ℕ} (s : Orbit a)

/-- Signed change of the integer numerator. -/
def jump (n : ℕ) : ℤ := (s.C (n + 1) : ℤ) - s.C n

theorem stepC_int (n : ℕ) :
    (s.C (n+1) : ℤ) + s.D n = (a n : ℤ) * s.C n := by
  exact_mod_cast s.stepC n

theorem stepD_int (n : ℕ) :
    (s.D (n+1) : ℤ) = (a n : ℤ) * s.D n := by
  exact_mod_cast s.stepD n

theorem jump_identity (n : ℕ) :
    s.jump (n+1) = (a n : ℤ)^2 * s.jump n -
      ((a n : ℤ)^2 - a n + 1 - a (n+1)) * s.C (n+1) := by
  unfold jump
  linear_combination s.stepC_int (n+1) - s.stepD_int n - (a n : ℤ) * s.stepC_int n

/-- The product of successive jumps is a square modulo their intermediate height. -/
theorem square_congruence (n : ℕ) :
    (s.C (n+1) : ℤ) ∣ (s.D n : ℤ)^2 - s.jump n * s.jump (n+1) := by
  refine ⟨((a n : ℤ) - 1) * s.D n -
    ((a (n+1) : ℤ) - 1) * s.jump n, ?_⟩
  unfold jump
  linear_combination (s.D n : ℤ) * s.stepC_int n -
    ((s.C (n+1) : ℤ) - s.C n) * s.stepC_int (n+1) +
    ((s.C (n+1) : ℤ) - s.C n) * s.stepD_int n

theorem jump_zero_iff (n : ℕ) : s.jump n = 0 ↔ s.C (n+1) = s.C n := by
  unfold jump
  omega

theorem zero_propagates (n : ℕ) (hz : s.jump n = 0)
    (ht : |s.jump (n+1)| < (s.C (n+1) : ℤ)) : s.jump (n+1) = 0 := by
  have hd : (s.C (n+1) : ℤ) ∣ s.jump (n+1) := by
    rw [s.jump_identity n, hz, mul_zero, zero_sub]
    rw [← neg_mul]
    exact dvd_mul_left _ _
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.abs_eq_natAbs] at ht
  omega

theorem sylvester_step (n : ℕ) (hz : s.jump n = 0) (hz' : s.jump (n+1) = 0) :
    a (n+1) + a n = a n ^ 2 + 1 := by
  have h := s.jump_identity n
  rw [hz, hz', mul_zero, zero_sub, eq_neg_iff_add_eq_zero, zero_add] at h
  have hp := s.posC (n+1)
  have he := (mul_eq_zero.mp h).resolve_right (by omega)
  zify
  linarith

theorem sylvester_of_late_zero (N : ℕ) (hN : ∀ n ≥ N, |s.jump n| < (s.C n : ℤ))
    (i : ℕ) (hi : N ≤ i) (hz : s.jump i = 0) : Sylvester a := by
  have all_zero (n : ℕ) (hn : i ≤ n) : s.jump n = 0 := by
    induction n, hn using Nat.le_induction with
    | base => exact hz
    | succ k _ ih => exact s.zero_propagates k ih (hN (k+1) (by omega))
  exact ⟨i, fun n hn => s.sylvester_step n (all_zero n hn) (all_zero (n+1) (by omega))⟩

theorem eventually_ne_zero (h : ¬ Sylvester a) : ∀ᶠ n in atTop, s.jump n ≠ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (s.small 1)
  have ht (n : ℕ) (hn : N ≤ n) : |s.jump n| < (s.C n : ℤ) := by
    simpa [jump] using hN n hn
  exact eventually_atTop.mpr ⟨N, fun n hn hz => h (s.sylvester_of_late_zero N ht n hn hz)⟩

/-- Every counterexample must escape every finite set of numerator values. -/
theorem escapes (h : ¬ Sylvester a) (B : ℕ) : ∀ᶠ n in atTop, B < s.C n := by
  filter_upwards [s.eventually_ne_zero h, s.small B] with n hn hs
  change (B : ℤ) * |s.jump n| < (s.C n : ℤ) at hs
  have hj : 1 ≤ |s.jump n| := abs_pos.mpr hn
  have hmul := mul_le_mul_of_nonneg_left hj (Int.natCast_nonneg B)
  omega

end Orbit
end Erdos243
