module

public import Erdos243.State
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Positivity

/-!
# Modular inverse columns and the arithmetic of an affine branch

Every integral orbit supplies a column modulo each height. In a separate
result over any field of characteristic zero, a sufficiently long affine
branch with bounded positive integral jumps has zero slope. No lifting of
the modular column to a low-degree algebraic column is assumed or proved.
-/

@[expose] public section

namespace Erdos243.Orbit

variable {a : ℕ → ℕ} (s : Orbit a)

/-- The column with entries -D has the required diagonal and satisfies
all the backward quadratic relations modulo C(j). -/
theorem inverse_column (j : ℕ) :
    (s.C j : ℤ) ∣ -(s.D j : ℤ) - s.jump j ∧
    ∀ i < j, (s.C j : ℤ) ∣
      -(s.D i : ℤ) * (-(s.D i : ℤ) + s.C j - s.C (i+1)) -
        ((s.C j : ℤ) - s.C i) * (-(s.D (i+1) : ℤ)) := by
  constructor
  · refine ⟨1 - (a j : ℤ), ?_⟩
    unfold jump
    linear_combination -s.stepC_int j
  · intro i _
    refine ⟨(s.D (i+1) : ℤ) - s.D i, ?_⟩
    linear_combination (s.D i : ℤ) * s.stepC_int i - (s.C i : ℤ) * s.stepD_int i

end Erdos243.Orbit

namespace Erdos243.Inverse

variable {K : Type*} [Field K]

/-- At an affine row the forward map becomes multiplication by 1+A. -/
theorem affine_step {Y Y' X z h A : K} (hne : X ≠ z)
    (hy : Y = h + A * (X-z))
    (hf : Y * (Y + X - (z+h)) = (X-z) * Y') :
    Y' = h * (1+A)^2 + A * (1+A) * (X-(z+h)) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [hy] at hf
  linear_combination -hf

variable [CharZero K]

/-- Two ratios of consecutive integral jumps determine a rational slope. -/
theorem slope_rational {a b c : ℕ} {A : K} (ha : 0 < a) (hb : 0 < b)
    (hu : (b : K) = a * (1+A)^2)
    (hv : (c : K) = b * (1+A*(1+A))^2) :
    ∃ r : ℚ, A = (r : K) := by
  let u : ℚ := (b : ℚ) / a
  let v : ℚ := (c : ℚ) / b
  have hu' : (u : K) = (1+A)^2 := by
    unfold u
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_eq_iff (by exact_mod_cast ha.ne')]
    rw [hu, mul_comm]
  have hv' : (v : K) = (1+A*(1+A))^2 := by
    unfold v
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_eq_iff (by exact_mod_cast hb.ne')]
    rw [hv, mul_comm]
  have hd : (2 : K) * (1 + (u : K)) ≠ 0 := by
    have hu0 : 0 < u := by unfold u; positivity
    have hq : (2 : ℚ) * (1 + u) ≠ 0 := by positivity
    exact_mod_cast hq
  refine ⟨((1+u)*(1+u)+u-v)/(2*(1+u)) - 1, ?_⟩
  simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_mul,
    Rat.cast_ofNat]
  apply eq_sub_iff_add_eq.mpr
  apply (eq_div_iff hd).mpr
  rw [hu', hv']
  ring

omit [CharZero K] in
/-- No cancellation takes place when the denominator of the slope squares. -/
theorem slope_denominator {A : ℕ → K} {n : ℕ} {p q : ℤ}
    (h0 : A 0 * (q : K) = p) (hc : IsCoprime p q)
    (hs : ∀ i < n, A (i+1) = A i * (1+A i)) :
    ∃ u : ℤ, IsCoprime u (q ^ (2^n)) ∧ A n * (↑(q ^ (2^n)) : K) = u := by
  induction n with
  | zero => exact ⟨p, by simpa using hc, by simpa using h0⟩
  | succ k ih =>
    obtain ⟨u, hcop, hu⟩ := ih (fun i hi => hs i (by omega))
    rw [pow_succ (2 : ℕ) k, pow_mul]
    let w := q ^ (2^k)
    have hsum : IsCoprime (w + u) w := by
      simpa only [mul_one, add_comm] using hcop.add_mul_left_left 1
    refine ⟨u * (w+u), (hcop.mul_left hsum).pow_right, ?_⟩
    rw [hs k (by omega), Int.cast_mul, Int.cast_add, Int.cast_pow, ← hu]
    unfold w
    ring

/-- The two reduced squares divide the jumps at the ends of the step. -/
theorem slope_divides {a b : ℕ} {A : K} {p q : ℤ}
    (hu : (b : K) = a * (1+A)^2)
    (hp : A * (q : K) = p) (hc : IsCoprime p q) :
    q^2 ∣ (a : ℤ) ∧ (q+p)^2 ∣ (b : ℤ) := by
  have hsum : IsCoprime (q+p) q := by
    simpa only [mul_one, add_comm] using hc.add_mul_left_left 1
  have he : (a : ℤ) * (q+p)^2 = q^2 * b := by
    apply (Int.cast_injective (α := K))
    push_cast
    rw [hu, ← hp]
    ring
  exact ⟨(show IsCoprime (q^2) ((q+p)^2) from hsum.symm.pow).dvd_of_dvd_mul_right
      ⟨b,he⟩,
    (show IsCoprime ((q+p)^2) (q^2) from hsum.pow).dvd_of_dvd_mul_left
      ⟨a, he.symm.trans (mul_comm _ _)⟩⟩

private theorem first_growth {p q : ℤ} (hq : 0 < q) (hp : p ≠ 0) (hn : q+p ≠ 0) :
    3 ≤ q^2 + p*(q+p) := by
  by_cases h : q = 1
  · subst q
    rcases (show p ≤ -2 ∨ 1 ≤ p from by omega) with ht | ht
    · nlinarith
    · nlinarith
  · have hq' : 2 ≤ q := by omega
    nlinarith [sq_nonneg (2*p+q)]

private theorem next_growth {u v t : ℤ} (ht : 0 ≤ t) (h : 4*t ≤ 3*(v+u)) :
    4*t^2 ≤ 3*(v^2+u*(v+u)) := by
  have hs := pow_le_pow_left₀ (show 0 ≤ 4*t by omega) h 2
  nlinarith [sq_nonneg (v-u)]

omit [CharZero K] in
private theorem numerator_growth {A : ℕ → K} {n : ℕ} {p q : ℤ}
    (h0 : A 0 * (q : K) = p) (hc : IsCoprime p q)
    (hq : 0 < q) (hp : p ≠ 0) (hn : q+p ≠ 0)
    (hs : ∀ i < n+1, A (i+1) = A i * (1+A i)) :
    ∃ u v : ℤ, IsCoprime u v ∧ A (n+1) * (v : K) = u ∧
      4 * (2 : ℤ)^(2^n) ≤ 3*(v+u) := by
  induction n with
  | zero =>
    have hsum : IsCoprime (q+p) q := by
      simpa only [mul_one, add_comm] using hc.add_mul_left_left 1
    refine ⟨p*(q+p), q^2, (hc.mul_left hsum).pow_right, ?_, ?_⟩
    · rw [hs 0 (by omega), Int.cast_mul, Int.cast_add, Int.cast_pow, ← h0]
      ring
    · simpa only [pow_zero, pow_one] using
        (show (4 : ℤ)*2 ≤ 3*(q^2+p*(q+p)) by linarith [first_growth hq hp hn])
  | succ k ih =>
    obtain ⟨u,v,hcop,hu,hl⟩ := ih (fun i hi => hs i (by omega))
    have hsum : IsCoprime (v+u) v := by
      simpa only [mul_one, add_comm] using hcop.add_mul_left_left 1
    refine ⟨u*(v+u), v^2, (hcop.mul_left hsum).pow_right, ?_, ?_⟩
    · rw [hs (k+1) (by omega), Int.cast_mul, Int.cast_add, Int.cast_pow, ← hu]
      ring
    · rw [pow_succ (2 : ℕ) k, pow_mul]
      exact next_growth (by positivity) hl

/-- After n+2 steps a nonzero slope makes the *last* integral jump
at least double exponential. No upper bound on previous jumps is needed. -/
theorem last_jump {A : ℕ → K} {h : ℕ → ℕ} {n : ℕ}
    (ha : 0 < h 0) (hb : 0 < h 1) (hc : 0 < h (n+2)) (hne : A 0 ≠ 0)
    (hs : ∀ i < n+2, A (i+1) = A i * (1+A i))
    (hj : ∀ i < n+2, (h (i+1) : K) = h i * (1+A i)^2) :
    2 ^ (2 ^ (n+1)) ≤ h (n+2) := by
  have h1 := hj 1 (by omega)
  rw [hs 0 (by omega)] at h1
  obtain ⟨r, hr⟩ := slope_rational ha hb (hj 0 (by omega)) h1
  have hq : (0 : ℤ) < r.den := by exact_mod_cast r.den_pos
  have hq' : (r.den : K) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  have h0 : A 0 * ((r.den : ℤ) : K) = r.num := by
    rw [hr, Rat.cast_def, Int.cast_natCast, div_mul_cancel₀ _ hq']
  have hp : r.num ≠ 0 := by
    intro he
    rw [he, Int.cast_zero, Int.cast_natCast] at h0
    exact (mul_ne_zero hne hq') h0
  have hn : (r.den : ℤ) + r.num ≠ 0 := by
    intro he
    have hz : (1+A 0) * (r.den : K) = 0 := by
      rw [Int.cast_natCast] at h0
      have hh := congrArg (fun x : ℤ => (x : K)) he
      simp only [Int.cast_add, Int.cast_zero, Int.cast_natCast] at hh
      linear_combination h0 + hh
    have heq := (mul_eq_zero.mp hz).resolve_right hq'
    have hh := hj 0 (by omega)
    rw [heq, zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
    exact (Nat.cast_ne_zero.mpr hb.ne') hh
  obtain ⟨u,v,hcop,hu,hl⟩ := numerator_growth (n := n) h0 r.isCoprime_num_den hq hp hn
    (fun i hi => hs i (by omega))
  have hd := (slope_divides (hj (n+1) (by omega)) hu hcop).2
  have hm := Int.le_of_dvd (show (0 : ℤ) < h (n+2) by exact_mod_cast hc) hd
  have ht : (0 : ℤ) ≤ 2 ^ (2 ^ n) := by positivity
  have hg : (2 : ℤ) ^ (2 ^ (n+1)) ≤ h (n+2) := by
    rw [pow_succ (2 : ℕ) n, pow_mul]
    exact (pow_le_pow_left₀ ht (show (2 : ℤ) ^ (2 ^ n) ≤ v+u by omega) 2).trans hm
  exact_mod_cast hg

/-- A finite rigidity statement over any field of characteristic zero. -/
theorem affine_constant {A : ℕ → K} {h : ℕ → ℕ} {n : ℕ}
    (ha : 0 < h 0) (hb : 0 < h 1) (hc : 0 < h (n+2))
    (hs : ∀ i < n+2, A (i+1) = A i * (1+A i))
    (hj : ∀ i < n+2, (h (i+1) : K) = h i * (1+A i)^2)
    (hl : h (n+2) < 2 ^ (2 ^ (n+1))) :
    ∀ i ≤ n+2, A i = 0 ∧ h i = h 0 := by
  have hz : A 0 = 0 := by
    by_contra hn
    exact hl.not_ge (last_jump ha hb hc hn hs hj)
  intro i hi
  induction i with
  | zero => exact ⟨hz,rfl⟩
  | succ k ih =>
    obtain ⟨hk,he⟩ := ih (by omega)
    refine ⟨by rw [hs k hi, hk, zero_mul], ?_⟩
    have ht := hj k hi
    rw [hk, he, add_zero, one_pow, mul_one] at ht
    exact Nat.cast_inj.mp ht

end Erdos243.Inverse
