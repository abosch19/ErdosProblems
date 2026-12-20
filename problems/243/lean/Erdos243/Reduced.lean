module

public import Erdos243.Crossings
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Reduction and the loss of a prime

The natural numbers `p n` and `v n` are the coprime numerator and
denominator of `C n / D n`. We keep the cancellation factor `k n` explicit.
-/

@[expose] public section

open Filter

namespace Erdos243.Orbit

variable {a : ℕ → ℕ} (s : Orbit a)

def G (n : ℕ) := Nat.gcd (s.C n) (s.D n)
def p (n : ℕ) := s.C n / s.G n
def v (n : ℕ) := s.D n / s.G n
def k (n : ℕ) := s.G (n+1) / s.G n
def q (n : ℕ) := s.k n * s.p (n+1)

theorem posG (n : ℕ) : 0 < s.G n := Nat.gcd_pos_of_pos_left _ (s.posC n)

theorem G_mul_p (n : ℕ) : s.G n * s.p n = s.C n :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem G_mul_v (n : ℕ) : s.G n * s.v n = s.D n :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

theorem G_mul_k (n : ℕ) : s.G n * s.k n = s.G (n+1) := by
  obtain ⟨hc, hd⟩ := s.common_persists (Nat.le_succ n)
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  exact Nat.mul_div_cancel' (Nat.dvd_gcd hc hd)

theorem G_mul_q (n : ℕ) : s.G n * s.q n = s.C (n+1) := by
  rw [q, ← mul_assoc, G_mul_k, G_mul_p]

theorem posp (n : ℕ) : 0 < s.p n := by
  have hp := s.posC n
  rw [← s.G_mul_p] at hp
  exact Nat.pos_of_mul_pos_left hp

theorem posv (n : ℕ) : 0 < s.v n := by
  have hp := s.posD n
  rw [← s.G_mul_v] at hp
  exact Nat.pos_of_mul_pos_left hp

theorem posk (n : ℕ) : 0 < s.k n := by
  have hp := s.posG (n+1)
  rw [← s.G_mul_k] at hp
  exact Nat.pos_of_mul_pos_left hp

theorem posq (n : ℕ) : 0 < s.q n := Nat.mul_pos (s.posk n) (s.posp (n+1))

theorem reduced (n : ℕ) : (s.p n).Coprime (s.v n) :=
  Nat.coprime_div_gcd_div_gcd (s.posG n)

theorem reduced_step (n : ℕ) : s.q n + s.v n = a n * s.p n := by
  apply Nat.eq_of_mul_eq_mul_left (s.posG n)
  rw [mul_add, G_mul_q, G_mul_v, mul_left_comm, G_mul_p, stepC]

theorem reduced_denominator (n : ℕ) : s.k n * s.v (n+1) = a n * s.v n := by
  apply Nat.eq_of_mul_eq_mul_left (s.posG n)
  rw [← mul_assoc, G_mul_k, G_mul_v, mul_left_comm, G_mul_v, stepD]

/-- Consecutive reduced numerators are coprime even across a cancellation. -/
theorem coprime_next (n : ℕ) : (s.p n).Coprime (s.p (n+1)) := by
  let d := Nat.gcd (s.p n) (s.p (n+1))
  have hp : d ∣ s.p n := Nat.gcd_dvd_left _ _
  have hq : d ∣ s.q n := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have hv : d ∣ s.v n := by
    apply (Nat.dvd_add_iff_right hq).mpr
    rw [s.reduced_step]
    exact dvd_mul_of_dvd_right hp _
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_coprimes (s.reduced n) hp hv)

theorem p_next_le_q (n : ℕ) : s.p (n+1) ≤ s.q n := by
  exact Nat.le_of_dvd (s.posq n) (dvd_mul_left _ _)

theorem small_q : ∀ᶠ n in atTop, s.q n ≤ 2 * s.p n := by
  filter_upwards [s.small 1] with n hn
  apply le_of_mul_le_mul_left _ (s.posG n)
  rw [G_mul_q, mul_left_comm, G_mul_p]
  have he := le_abs_self ((s.C (n+1) : ℤ) - s.C n)
  omega

/-- In a counterexample even the reduced numerator tends to infinity. -/
theorem reduced_escapes (hu : ¬ Sylvester a) (B : ℕ) :
    ∀ᶠ n in atTop, B < s.p n := by
  filter_upwards [s.eventually_ne_zero hu, s.small B] with n hn hs
  have hne : (s.q n : ℤ) - s.p n ≠ 0 := by
    intro he
    have eq : s.q n = s.p n := by omega
    apply hn
    rw [s.jump_zero_iff, ← s.G_mul_q, ← s.G_mul_p n, eq]
  have hb : (s.G n : ℤ) ≤ |(s.C (n+1) : ℤ) - s.C n| := by
    have hg : (0 : ℤ) ≤ s.G n := Int.natCast_nonneg _
    rw [← s.G_mul_q n, ← s.G_mul_p n]
    push_cast
    rw [← mul_sub, abs_mul, abs_of_nonneg hg]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show (1 : ℤ) ≤ |(s.q n : ℤ) - s.p n| from abs_pos.mpr hne) hg
  have lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg B)) hs
  have lt' : B * s.G n < s.C n := by exact_mod_cast lt
  rw [mul_comm, ← s.G_mul_p] at lt'
  exact (Nat.mul_lt_mul_left (s.posG n)).mp lt'

theorem prime_avoided {P n : ℕ} (hP : 1 < P) (hv : P ∣ s.v n) :
    ¬ P ∣ s.p n := by
  intro hp
  exact hP.ne' (Nat.eq_one_of_dvd_coprimes (s.reduced n) hp hv)

theorem prime_both {P n : ℕ} (hP : Nat.Prime P)
    (hd : P ∣ a n ∨ P ∣ s.v n) (hq : P ∣ s.q n) :
    P ∣ a n ∧ P ∣ s.v n := by
  have hv : P ∣ s.v n := by
    rcases hd with ha | hv
    · apply (Nat.dvd_add_iff_right hq).mpr
      rw [s.reduced_step]
      exact dvd_mul_of_dvd_left ha _
    · exact hv
  have hmul := dvd_add hq hv
  rw [s.reduced_step] at hmul
  exact ⟨(hP.dvd_mul.mp hmul).resolve_right (s.prime_avoided hP.one_lt hv), hv⟩

/-- A prime dividing either input but missing in the next denominator costs
at least its square in the cancellation factor. -/
theorem square_dvd_of_loss {P n : ℕ} (hP : Nat.Prime P)
    (hd : P ∣ a n ∨ P ∣ s.v n) (hl : ¬ P ∣ s.v (n+1)) : P^2 ∣ s.k n := by
  have hm : P ∣ s.k n * s.v (n+1) := by
    rw [s.reduced_denominator]
    exact hP.dvd_mul.mpr hd
  have hk := (hP.dvd_mul.mp hm).resolve_right hl
  obtain ⟨ha,hv⟩ := s.prime_both hP hd (dvd_mul_of_dvd_left hk (s.p (n+1)))
  apply ((hP.coprime_iff_not_dvd.mpr hl).pow_left 2).dvd_of_dvd_mul_right
  rw [s.reduced_denominator, pow_two]
  exact Nat.mul_dvd_mul ha hv

end Erdos243.Orbit
