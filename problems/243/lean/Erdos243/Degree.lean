module

public import Erdos243.Inverse
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# An exact degree test for backward columns

Suppose every difference between the final height and an earlier one
is divisible exactly once by the same prime p. Suppose also the last jump
is a unit modulo p. The reciprocal variable p / y gives an Eisenstein
polynomial of degree 2^n for a column of length n.
-/

@[expose] public section

open Polynomial IntermediateField

namespace Erdos243.Inverse

/-- A primitive polynomial with constant coefficient -p and exactly
one coefficient not divisible by p, in position n. -/
theorem eisenstein_degree {p a : ℤ} {n : ℕ} {P : ℤ[X]} (hp : Prime p)
    (hu : ¬ p ∣ a) (hc : P.coeff 0 = 1) (hd : P.natDegree < n) :
    let f := C a * X^n - C p * P
    Irreducible (f.map (Int.castRingHom ℚ)) ∧ (f.map (Int.castRingHom ℚ)).natDegree = n := by
  let f := C a * X^n - C p * P
  have ha : a ≠ 0 := by rintro rfl; exact hu (dvd_zero p)
  have hn : n ≠ 0 := by omega
  have hdeg : f.natDegree = n := by
    have h := natDegree_C_mul_X_pow n a ha
    exact (natDegree_sub_eq_left_of_natDegree_lt
      ((natDegree_C_mul_le p P).trans_lt (hd.trans_eq h.symm))).trans h
  have htop : f.coeff n = a := by
    simp [f, coeff_X_pow, coeff_eq_zero_of_natDegree_lt hd]
  have hbot : f.coeff 0 = -p := by
    simp [f, coeff_X_pow, hc, Ne.symm hn]
  have hprim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    have hm := (C_dvd_iff_dvd_coeff r f).mp hr
    apply (hp.coprime_iff_not_dvd.mpr hu).isUnit_of_dvd'
    · simpa only [hbot, dvd_neg] using hm 0
    · simpa only [htop] using hm n
  have hir : Irreducible f := by
    apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
      _ _ _ _ hprim
    · rwa [Ideal.mem_span_singleton, leadingCoeff, hdeg, htop]
    · intro i hi
      rw [coe_lt_degree, hdeg] at hi
      simp [Ideal.mem_span_singleton, f, coeff_X_pow, hi.ne]
    · rw [← natDegree_pos_iff_degree_pos, hdeg]
      omega
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hbot, dvd_neg, sq]
      rintro ⟨k,hk⟩
      apply hp.not_dvd_one
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ hp.ne_zero
      rw [mul_one, ← mul_assoc, ← hk]
  refine ⟨(IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hir, ?_⟩
  exact (natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) f).trans hdeg

variable {K : Type*} [Field K] [CharZero K]

private theorem column_poly {n : ℕ} {p : ℤ} {u : ℕ → ℤ} {y : ℕ → K} {x : K}
    (hp : Prime p) (h0 : y 0 * x = p)
    (hu : ∀ i < n, ¬ p ∣ u i)
    (hy : ∀ i < n, y i * (y i + p * (u (i+1) : K)) = p * (u i : K) * y (i+1)) :
    ∃ (q : ℤ) (P : ℤ[X]), ¬ p ∣ q ∧ P.coeff 0 = 1 ∧ P.natDegree < 2 ^ n ∧
      y n * q * x ^ (2 ^ n) = p * aeval x P := by
  induction n with
  | zero =>
    exact ⟨1,1,hp.not_dvd_one,by simp,by simp,by simpa using h0⟩
  | succ i ih =>
    obtain ⟨q,P,hq,hc,hd,he⟩ := ih (fun k hk => hu k (by omega))
      (fun k hk => hy k (by omega))
    let d := 2 ^ i
    have hd0 : 0 < d := by unfold d; positivity
    have hh : ¬ p ∣ u i * q^2 := by
      intro hi
      have h := (hp.dvd_or_dvd hi).resolve_left (hu i (by omega))
      rw [sq] at h
      exact (hp.dvd_or_dvd h).elim hq hq
    refine ⟨u i * q^2, P * (P + C (u (i+1)*q) * X^d), hh, ?_, ?_, ?_⟩
    · simp [hc, coeff_X_pow, hd0.ne]
    · have hqdeg : (P + C (u (i+1)*q) * X^d).natDegree ≤ d := by
        apply (natDegree_add_le _ _).trans
        exact max_le hd.le ((natDegree_C_mul_le _ _).trans (natDegree_X_pow d).le)
      rw [pow_succ]
      change P.natDegree < d at hd
      change _ < d * 2
      exact natDegree_mul_le.trans_lt (by omega)
    · rw [pow_succ (2 : ℕ), pow_mul]
      simp only [map_mul, map_add, map_pow, map_intCast, aeval_X, eq_intCast, Int.cast_mul,
        Int.cast_pow]
      have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
      apply mul_left_cancel₀ hp0
      unfold d
      linear_combination -(q : K)^2 * (x^(2^i))^2 * hy i (by omega) +
        (y i * (q : K) * x^(2^i) + p * aeval x P + p * (u (i+1) : K) * q * x^(2^i)) * he

/-- In a column of length n take p*u(i) to be the difference of the
last height and height i. If these differences have p-adic order one
and the diagonal h has order zero, every branch has degree exactly 2^n.
There is no sign condition, and the final displacement may be zero. -/
theorem full_degree {n : ℕ} {p h : ℤ} {u : ℕ → ℤ} {y : ℕ → K}
    (hp : Prime p) (hh : ¬ p ∣ h) (he : y n = h)
    (hu : ∀ i < n, ¬ p ∣ u i)
    (hy : ∀ i < n, y i * (y i + p * (u (i+1) : K)) = p * (u i : K) * y (i+1)) :
    Module.finrank ℚ ↥(ℚ⟮y 0⟯) = 2 ^ n := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h0 : y 0 ≠ 0 := by
    intro hz
    have hz' (i : ℕ) (hi : i ≤ n) : y i = 0 := by
      induction i with
      | zero => exact hz
      | succ k ih =>
        have ht := hy k hi
        have hn : (u k : K) ≠ 0 := by
          exact_mod_cast (show u k ≠ 0 from fun e => hu k hi (e ▸ dvd_zero p))
        rw [ih (by omega), zero_mul] at ht
        exact (mul_eq_zero.mp ht.symm).resolve_left (mul_ne_zero hp0 hn)
    have hzero : (h : K) = 0 := he.symm.trans (hz' n le_rfl)
    exact hh ((Int.cast_eq_zero.mp hzero).symm ▸ dvd_zero p)
  let x := (p : K) / y 0
  have hx : y 0 * x = p := by unfold x; rw [mul_div_cancel₀ _ h0]
  obtain ⟨q,P,hq,hc,hd,hval⟩ := column_poly hp hx hu hy
  rw [he] at hval
  have huq : ¬ p ∣ h*q := by
    intro hdv
    exact (hp.dvd_or_dvd hdv).elim hh hq
  let f : ℤ[X] := C (h*q) * X^(2^n) - C p * P
  let g : ℚ[X] := f.map (Int.castRingHom ℚ)
  have heisen : Irreducible g ∧ g.natDegree = 2^n := eisenstein_degree hp huq hc hd
  have hroot : aeval x g = 0 := by
    change aeval x (f.map (algebraMap ℤ ℚ)) = 0
    rw [aeval_map_algebraMap]
    unfold f
    simp only [map_sub, map_mul, map_pow, eq_intCast, map_intCast, aeval_X]
    exact sub_eq_zero.mpr hval
  have hint : IsIntegral ℚ x := (show IsAlgebraic ℚ x from
    ⟨g,heisen.1.ne_zero,hroot⟩).isIntegral
  have hfield : ℚ⟮y 0⟯ = ℚ⟮x⟯ := by
    apply le_antisymm <;> rw [adjoin_simple_le_iff]
    · have hyy : (p : K) / x = y 0 := div_div_cancel₀ hp0
      rw [← hyy]
      exact div_mem (intCast_mem _ _) (mem_adjoin_simple_self ℚ x)
    · exact div_mem (intCast_mem _ _) (mem_adjoin_simple_self ℚ (y 0))
  rw [hfield, adjoin.finrank hint, ← minpoly.eq_of_irreducible heisen.1 hroot,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr heisen.1.ne_zero))]
  exact heisen.2

/-- The test stated directly in terms of the integer heights C. -/
theorem degree_of_differences {n : ℕ} {p : ℤ} {c : ℕ → ℤ} {y : ℕ → K}
    (hp : Prime p) (hj : ¬ p ∣ c (n+1) - c n)
    (hd : ∀ i < n, p ∣ c n - c i ∧ ¬ p^2 ∣ c n - c i)
    (he : y n = ((c (n+1) - c n : ℤ) : K))
    (hy : ∀ i < n, y i * (y i + ((c n - c (i+1) : ℤ) : K)) =
      ((c n - c i : ℤ) : K) * y (i+1)) :
    Module.finrank ℚ ↥(ℚ⟮y 0⟯) = 2 ^ n := by
  let u := fun i => (c n - c i) / p
  have heq (i : ℕ) (hi : i ≤ n) : c n - c i = p * u i := by
    rcases hi.eq_or_lt with he' | hl
    · simp [he', u]
    exact (Int.mul_ediv_cancel' (hd i hl).1).symm
  apply full_degree (u := u) hp hj he
  · intro i hi hpi
    apply (hd i hi).2
    rw [sq, heq i hi.le]
    exact mul_dvd_mul dvd_rfl hpi
  · intro i hi
    have H := hy i hi
    rw [heq i hi.le, heq (i+1) hi, Int.cast_mul, Int.cast_mul] at H
    exact H

end Erdos243.Inverse
