module

public import Erdos243.Inverse
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Rat.Squarefree

/-!
# A backward column soluble modulo every positive integer

The jumps in order are 4900, 75, 625, 9. We exhibit solutions to the
entire last column over every ZMod n with n > 0, and exclude a solution
over the rationals. No infinite orbit is asserted by this calculation.
-/

@[expose] public section

namespace Erdos243.Inverse

/-- The diagonal entry is 9. The three unknowns go backwards from it. -/
def LastColumn (R : Type*) [CommRing R] : Prop :=
  ∃ x y z : R, x^2 = 5625 ∧ y * (y+625) = 700*x ∧ z * (z+700) = 5600*y

/-- Only one of the four possible values of y permits real roots. -/
theorem last_column_real {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x y z : K} (h1 : x^2 = 5625) (h2 : y * (y+625) = 700*x)
    (h3 : z * (z+700) = 5600*y) :
    x = 75 ∧ y = 75 ∧ ((z+350)/50)^2 = 217 := by
  have hx : (x-75)*(x+75) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp hx with hx | hx
  · have hy : (y-75)*(y+700) = 0 := by linear_combination h2 + 700 * hx
    rcases mul_eq_zero.mp hy with hy | hy
    · refine ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy, ?_⟩
      rw [sub_eq_zero.mp hy] at h3
      field_simp
      linarith
    · nlinarith [sq_nonneg (z+350)]
  · have hy : (y+100)*(y+525) = 0 := by linear_combination h2 + 700 * hx
    rcases mul_eq_zero.mp hy with hy | hy <;> nlinarith [sq_nonneg (z+350)]

theorem no_rational_column : ¬ LastColumn ℚ := by
  rintro ⟨x,y,z,hx,hy,hz⟩
  have h := (last_column_real hx hy hz).2.2
  have hs : IsSquare ((217 : ℕ) : ℚ) := by
    exact (isSquare_iff_exists_sq _).mpr ⟨(z+350)/50, by simpa using h.symm⟩
  obtain ⟨n,hn⟩ := (isSquare_iff_exists_sq _).mp (Rat.isSquare_natCast_iff.mp hs)
  rcases le_or_gt n 14 with ht | ht
  · have hsmall := Nat.pow_le_pow_left ht 2
    omega
  · have hlarge := Nat.pow_le_pow_left (show 15 ≤ n from ht) 2
    omega

private theorem from_square {R : Type*} [CommRing R]
    (hs : IsSquare (217 : R) ∨ IsSquare (-31 : R) ∨ IsSquare (-7 : R) ∨ IsSquare (-23 : R)) :
    LastColumn R := by
  simp only [isSquare_iff_exists_sq] at hs
  rcases hs with ⟨s,h⟩ | ⟨s,h⟩ | ⟨s,h⟩ | ⟨s,h⟩
  · refine ⟨75,75,-350+50*s, by ring, by ring, ?_⟩
    linear_combination -2500*h
  · refine ⟨75,-700,-350+350*s, by ring, by ring, ?_⟩
    linear_combination -122500*h
  · refine ⟨-75,-100,-350+250*s, by ring, by ring, ?_⟩
    linear_combination -62500*h
  · refine ⟨-75,-525,-350+350*s, by ring, by ring, ?_⟩
    linear_combination -122500*h

/-- Lift a simple square root one power at a time. -/
private theorem lift_square {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    {a : ℤ} (ha : (a : ZMod p) ≠ 0) (hs : IsSquare (a : ZMod p)) (n : ℕ) :
    IsSquare (a : ZMod (p^n)) := by
  have step (k : ℕ) : ∃ x : ℤ, (p : ℤ)^(k+1) ∣ x^2 - a := by
    induction k with
    | zero =>
      obtain ⟨s,h⟩ := (isSquare_iff_exists_sq _).mp hs
      obtain ⟨x,rfl⟩ := ZMod.intCast_surjective s
      refine ⟨x,?_⟩
      rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h, sub_self]
    | succ k ih =>
      obtain ⟨x,b,hb⟩ := ih
      have hh : ((x : ZMod p))^2 = a := by
        have hdiv : (p : ℤ) ∣ x^2-a :=
          (dvd_pow_self _ (Nat.succ_ne_zero k)).trans ⟨b,hb⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiv
        push_cast at hdiv
        exact sub_eq_zero.mp hdiv
      have hn : (x : ZMod p) ≠ 0 := by
        intro he
        rw [he, zero_pow (by decide : 2 ≠ 0)] at hh
        exact ha hh.symm
      obtain ⟨t,ht⟩ := ZMod.intCast_surjective ((b : ZMod p) / (2*(x : ZMod p)))
      have hd : (p : ℤ) ∣ b-2*x*t := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ht, mul_div_cancel₀ _ (mul_ne_zero h2 hn), sub_self]
      obtain ⟨u,hu⟩ := hd
      refine ⟨x-(p : ℤ)^(k+1)*t, u + p^k*t^2, ?_⟩
      simp only [pow_succ] at hb ⊢
      linear_combination hb + ((p : ℤ)^k * p) * hu
  obtain ⟨x,hx⟩ := step n
  have hd : (↑(p^n : ℕ) : ℤ) ∣ x^2-a := by
    rw [Int.natCast_pow]
    exact (pow_dvd_pow _ (Nat.le_succ n)).trans hx
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  exact (isSquare_iff_exists_sq _).mpr ⟨x,(sub_eq_zero.mp hd).symm⟩

private theorem two_square (n : ℕ) : IsSquare (217 : ZMod (2^n)) := by
  have step (i : ℕ) : ∃ t b : ℤ, (2*t+1)^2 - 217 = 2^(i+3) * b := by
    induction i with
    | zero => exact ⟨0,-27,by norm_num⟩
    | succ i ih =>
      obtain ⟨t,b,hb⟩ := ih
      refine ⟨t + 2^(i+1)*b, (1+t)*b + 2^i*b^2, ?_⟩
      simp only [pow_succ] at hb ⊢
      linear_combination hb
  obtain ⟨t,b,hb⟩ := step n
  have hd : (↑(2^n : ℕ) : ℤ) ∣ (2*t+1)^2 - 217 := by
    push_cast
    exact (pow_dvd_pow _ (Nat.le_add_right n 3)).trans ⟨b,hb⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  exact (isSquare_iff_exists_sq _).mpr ⟨2*(t : ZMod (2^n))+1,(sub_eq_zero.mp hd).symm⟩

private theorem seven_data :
    ((-31 : ℤ) : ZMod 7) ≠ 0 ∧ IsSquare ((-31 : ℤ) : ZMod 7) :=
  ⟨by decide,(isSquare_iff_exists_sq _).mpr ⟨2,by decide⟩⟩

private theorem thirty_one_data :
    ((-23 : ℤ) : ZMod 31) ≠ 0 ∧ IsSquare ((-23 : ℤ) : ZMod 31) :=
  ⟨by decide,(isSquare_iff_exists_sq _).mpr ⟨15,by decide⟩⟩

private theorem prime_column {p : ℕ} (hp : p.Prime) (n : ℕ) :
    LastColumn (ZMod (p^n)) := by
  apply from_square
  by_cases ht : p = 2
  · subst p
    exact Or.inl (two_square n)
  let : Fact p.Prime := ⟨hp⟩
  have hn (r : ℕ) (hr : r.Prime) (hne : p ≠ r) : (r : ZMod p) ≠ 0 :=
    fun hz => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp
      ((ZMod.natCast_eq_zero_iff r p).mp hz))
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using hn 2 Nat.prime_two ht
  by_cases h7 : p = 7
  · subst p
    right; left
    have hh := lift_square (p := 7) (a := -31) h2 seven_data.1 seven_data.2 n
    simpa using hh
  by_cases h31 : p = 31
  · subst p
    right; right; right
    have hh := lift_square (p := 31) (a := -23) h2 thirty_one_data.1 thirty_one_data.2 n
    simpa using hh
  have ha : ((-31 : ℤ) : ZMod p) ≠ 0 := by
    simpa using hn 31 (by decide) h31
  have hb : ((-7 : ℤ) : ZMod p) ≠ 0 := by
    simpa using hn 7 (by decide) h7
  by_cases hs : IsSquare ((-31 : ℤ) : ZMod p)
  · right; left
    simpa using lift_square h2 ha hs n
  by_cases hw : IsSquare ((-7 : ℤ) : ZMod p)
  · right; right; left
    simpa using lift_square h2 hb hw n
  have hprod : (↑((-31 : ℤ)*(-7)) : ZMod p) ≠ 0 := by
    rw [Int.cast_mul]
    exact mul_ne_zero ha hb
  have hh : IsSquare (↑((-31 : ℤ)*(-7)) : ZMod p) := by
    apply (legendreSym.eq_one_iff p (a := (-31)*(-7)) hprod).mp
    rw [legendreSym.mul, (legendreSym.eq_neg_one_iff p).mpr hs,
      (legendreSym.eq_neg_one_iff p).mpr hw]
    norm_num
  left
  have hd := lift_square (a := (-31)*(-7)) h2 hprod hh n
  norm_num at hd
  exact hd

private theorem product_column {a b : ℕ} (hc : a.Coprime b)
    (ha : LastColumn (ZMod a)) (hb : LastColumn (ZMod b)) :
    LastColumn (ZMod (a*b)) := by
  obtain ⟨x,y,z,hx,hy,hz⟩ := ha
  obtain ⟨u,v,w,hu,hv,hw⟩ := hb
  let e := ZMod.chineseRemainder hc
  refine ⟨e.symm (x,u),e.symm (y,v),e.symm (z,w),?_,?_,?_⟩ <;>
    apply e.injective <;> simp only [map_pow, map_mul, map_add, map_ofNat,
      RingEquiv.apply_symm_apply] <;> apply Prod.ext
  · exact hx
  · exact hu
  · exact hy
  · exact hv
  · exact hz
  · exact hw

/-- All three equations hold simultaneously modulo each positive integer.
The solutions are allowed to depend on the modulus. -/
theorem every_modulus (n : ℕ) (hn : 0 < n) : LastColumn (ZMod n) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp => exact prime_column hp k
  | coprime a b ha hb hc ih jh => exact product_column hc (ih (by omega)) (jh (by omega))

theorem modular_without_rational :
    (∀ n : ℕ, 0 < n → LastColumn (ZMod n)) ∧ ¬ LastColumn ℚ :=
  ⟨every_modulus, no_rational_column⟩

end Erdos243.Inverse
