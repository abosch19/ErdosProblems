module

public import Erdos243.Reduced
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# A finite bound on the number of terms with small prime divisors

For a fixed positive integer `T`, the quantity `gcd (D n) (C n * T)` at least
doubles whenever `a n` and `T` share a prime. We use `T = M!` to find a
multiplier with no prime divisor at most `M`.
-/

@[expose] public section

open Filter

namespace Erdos243.Orbit

variable {a : ℕ → ℕ} (s : Orbit a)

def potential (T n : ℕ) := Nat.gcd (s.D n) (s.C n * T)

theorem potential_lower (T n : ℕ) : 1 ≤ s.potential T n :=
  Nat.gcd_pos_of_pos_left _ (s.posD n)

theorem potential_upper {T : ℕ} (ht : 0 < T) (n : ℕ) :
    s.potential T n ≤ s.C n * T :=
  Nat.le_of_dvd (Nat.mul_pos (s.posC n) ht) (Nat.gcd_dvd_right _ _)

/-- The factor on the left can be any common divisor, including the full gcd. -/
theorem potential_step {T d n : ℕ} (ht : d ∣ T) (ha : d ∣ a n) :
    d * s.potential T n ∣ s.potential T (n+1) := by
  have hd : s.potential T n ∣ s.D n := Nat.gcd_dvd_left _ _
  have hc : s.potential T n ∣ s.C n * T := Nat.gcd_dvd_right _ _
  apply Nat.dvd_gcd
  · rw [s.stepD]
    exact Nat.mul_dvd_mul ha hd
  · have h : d * s.potential T n ∣ s.D n * T := by
      rw [mul_comm (s.D n)]
      exact Nat.mul_dvd_mul ht hd
    apply (Nat.dvd_add_iff_left h).mpr
    rw [← add_mul, s.stepC, mul_assoc]
    exact Nat.mul_dvd_mul ha hc

theorem potential_geometric {T m l : ℕ}
    (h : ∀ i, m ≤ i → i < m + l → ∃ P, Nat.Prime P ∧ P ∣ T ∧ P ∣ a i) :
    2^l ≤ s.potential T (m+l) := by
  induction l with
  | zero => exact s.potential_lower T m
  | succ l ih =>
    obtain ⟨P,hP,ht,ha⟩ := h (m+l) (by omega) (by omega)
    rw [pow_succ', ← add_assoc]
    exact le_trans
      (Nat.mul_le_mul hP.two_le (ih fun i hi hi' => h i hi (by omega)))
      (Nat.le_of_dvd (s.potential_lower T (m+l+1)) (s.potential_step ht ha))

theorem slow_C : ∀ᶠ n in atTop, 3 * s.C (n+1) ≤ 4 * s.C n := by
  filter_upwards [s.small 3] with n hn
  have he := le_abs_self ((s.C (n+1) : ℤ) - s.C n)
  omega

theorem C_geometric (m : ℕ) (h : ∀ i ≥ m, 3 * s.C (i+1) ≤ 4 * s.C i) (j : ℕ) :
    s.C (m+2*j) ≤ 2^j * s.C m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := h (m+2*j) (by omega)
    have h2 := h (m+2*j+1) (by omega)
    rw [show m+2*(j+1) = m+2*j+1+1 by omega, pow_succ', mul_assoc]
    omega

private theorem double_le_pow (B : ℕ) : 2*B ≤ 2^B := by
  induction B with
  | zero => decide
  | succ B ih =>
    have hb : B < 2^B := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

private theorem factorial_bound {B c : ℕ} (hc : c ≤ B) (hb : 1 ≤ B) :
    c * Nat.factorial (2*B) < 2^((2*B)^2) := by
  have h1 : c < 2^(2*B*B) :=
    lt_of_lt_of_le (lt_of_le_of_lt hc Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have h2 : Nat.factorial (2*B) ≤ 2^(2*B*B) := by
    refine le_trans (Nat.factorial_le_pow _) ?_
    rw [show 2*B*B = B*(2*B) by ring, pow_mul 2 B]
    exact Nat.pow_le_pow_left (double_le_pow _) _
  rw [show (2*B)^2 = 2*B*B + 2*B*B by ring, pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left c h2)
    ((Nat.mul_lt_mul_right (by positivity)).mpr h1)

/-- For every sufficiently large even `M = 2B` there is a term in the next
`2M²` positions with no prime divisor below or equal to `M`. -/
theorem large_factors {m B : ℕ} (hslow : ∀ i ≥ m, 3 * s.C (i+1) ≤ 4 * s.C i)
    (hb : s.C m ≤ B) :
    ∃ i, m ≤ i ∧ i < m + 2*(2*B)^2 ∧ ∀ P, Nat.Prime P → P ∣ a i → 2*B < P := by
  by_contra! h
  let M := 2*B
  have h1 : 2^(2*M^2) ≤ s.potential M.factorial (m + 2*M^2) := by
    apply s.potential_geometric
    intro i hi hi'
    obtain ⟨P,hP,ha,hle⟩ := h i hi hi'
    exact ⟨P,hP,Nat.dvd_factorial hP.pos hle,ha⟩
  have h2 := le_trans h1 (s.potential_upper (Nat.factorial_pos _) _)
  have h3 := le_trans h2 (Nat.mul_le_mul_right _ (s.C_geometric m hslow (M^2)))
  rw [two_mul, pow_add, mul_assoc] at h3
  have hf := factorial_bound hb (le_trans (s.posC m) hb)
  exact (not_lt_of_ge h3) ((Nat.mul_lt_mul_left (by positivity)).mpr hf)

end Erdos243.Orbit
