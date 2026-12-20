module

public import Erdos243.Reduced
public import Erdos243.OrbitConverse
public import Mathlib.Data.Rat.Lemmas

/-!
# Algebra of reverse steps

The bounds for integral points on hyperelliptic curves are external.
This file proves the critical-value alternatives, the exact identities
behind the second quartic, and the propagation of affine relations.
-/

@[expose] public section

namespace Erdos243.Backward

variable {K : Type*} [Field K] [CharZero K]

def first (c e f U V X : K) : K :=
  let Z := X*(c*X-e)
  4*V*Z*(Z+f)+U*e*f

def firstDerivative (c e f V X : K) : K :=
  4*V*(2*c*X-e)*(2*(X*(c*X-e))+f)

/-- Eliminating a common zero of the quartic and its derivative yields
two possibilities, valid also for a nonreal common zero. -/
theorem critical_cases {c e f U V X : K} (he : e ≠ 0) (hf : f ≠ 0) (hv : V ≠ 0)
    (hz : first c e f U V X = 0) (hd : firstDerivative c e f V X = 0) :
    U*e = V*f ∨ 4*U*c^2*f = V*(4*c*e*f-e^3) := by
  let Z := X*(c*X-e)
  change 4*V*Z*(Z+f)+U*e*f=0 at hz
  change 4*V*(2*c*X-e)*(2*Z+f)=0 at hd
  rcases mul_eq_zero.mp hd with hl | hr
  · have h := (mul_eq_zero.mp hl).resolve_left (mul_ne_zero (by norm_num) hv)
    have ht : 4*c*Z = -e^2 := by
      unfold Z
      linear_combination (2*c*X-e)*h
    right
    apply mul_left_cancel₀ he
    linear_combination 4*c^2*hz - V*(4*c*Z+4*c*f-e^2)*ht
  · left
    apply mul_left_cancel₀ hf
    linear_combination hz - V*(2*Z+f)*hr

theorem upper_of_critical {c e f U V : ℚ} (hc : 0 < c) (he : 0 < e) (hf : 0 < f)
    (hv : V ≠ 0) (h : U*e = V*f ∨ 4*U*c^2*f = V*(4*c*e*f-e^3)) :
    U/V ≤ f/e := by
  rcases h with h | h
  · exact (div_eq_div_iff hv he.ne').mpr (by linarith) |>.le
  · have heq : f/e-U/V = (2*c*f-e^2)^2/(4*c^2*e*f) := by
      field_simp
      linear_combination -e*h
    exact sub_nonneg.mp (heq.symm ▸ (by positivity : 0 ≤ (2*c*f-e^2)^2/(4*c^2*e*f)))

def second (A c e f Y : K) : K :=
  (2*(Y*(A*Y-c))+e)^2+4*c*f-2*e^2

omit [CharZero K] in
/-- At the second critical value a step further back removes a square. -/
theorem second_identity {A c e f U V X Y : K}
    (h : 4*U*c^2*f = V*(4*c*e*f-e^3))
    (hZ : c*(X*(c*X-e)) = Y*(A*Y-c)*(Y*(A*Y-c)+e)) :
    4*c^2*first c e f U V X = V*(2*(Y*(A*Y-c))+e)^2*second A c e f Y := by
  let J := Y*(A*Y-c)
  let Z := X*(c*X-e)
  change 4*c^2*(4*V*Z*(Z+f)+U*e*f) =
    V*(2*J+e)^2*((2*J+e)^2+4*c*f-2*e^2)
  change c*Z = J*(J+e) at hZ
  linear_combination e*h + 16*V*(c*Z+J*(J+e)+c*f)*hZ

/-- Algebraic alternatives for a repeated root of the second quartic. -/
theorem second_cases {A c e f Y : K}
    (h : second A c e f Y = 0)
    (hd : 4*(2*(Y*(A*Y-c))+e)*(2*A*Y-c) = 0) :
    4*c*f-2*e^2 = 0 ∨ (2*A*e-c^2)^2 + (2*A)^2*(4*c*f-2*e^2) = 0 := by
  let J := Y*(A*Y-c)
  change (2*J+e)^2+4*c*f-2*e^2 = 0 at h
  change 4*(2*J+e)*(2*A*Y-c) = 0 at hd
  rcases mul_eq_zero.mp hd with hl | hr
  · left
    have hz := (mul_eq_zero.mp hl).resolve_left (by norm_num : (4 : K) ≠ 0)
    linear_combination h - (2*J+e)*hz
  · right
    have ht : 4*A*J = -c^2 := by
      unfold J
      linear_combination (2*A*Y-c)*hr
    linear_combination (2*A)^2*h - (4*A*J+4*A*e-c^2)*ht

theorem second_simple {A c e f : ℚ} (ha : A ≠ 0) (h : e^2 < 2*c*f) :
    ¬ (4*c*f-2*e^2 = 0 ∨ (2*A*e-c^2)^2 + (2*A)^2*(4*c*f-2*e^2) = 0) := by
  have hp : 0 < 4*c*f-2*e^2 := by linarith
  have hh : 0 < (2*A*e-c^2)^2 + (2*A)^2*(4*c*f-2*e^2) := by positivity
  exact not_or.mpr ⟨hp.ne',hh.ne'⟩

/-- The equation used in the two-term reconstruction problem. -/
theorem sum_discriminant {y z : ℚ} (hy : y ≠ 0) (hz : z ≠ 0) (ht : y+z ≠ 0) :
    let r := -1/y-1/z
    r*(4/(y+z)+r) = (1/y-1/z)^2 := by
  dsimp
  field_simp
  ring

theorem unique_pair {y z a b : ℚ}
    (hy : y ≠ 0) (hz : z ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : y+z ≠ 0) (hs : y+z = a+b) (hr : -1/y-1/z = -1/a-1/b) :
    (y = a ∧ z = b) ∨ (y = b ∧ z = a) := by
  have hp : y*z = a*b := by
    field_simp at hr
    apply mul_left_cancel₀ ht
    linear_combination hr + y*z*hs
  have he : (y-a)*(y-b) = 0 := by linear_combination y*hs - hp
  rcases mul_eq_zero.mp he with h | h
  · exact Or.inl ⟨sub_eq_zero.mp h, by linarith⟩
  · exact Or.inr ⟨sub_eq_zero.mp h, by linarith⟩

def step (x d : ℚ) : ℚ := x+x^2/d

theorem complete_square (x : ℚ) {d : ℚ} (hd : d ≠ 0) :
    d*(4*step x d+d) = (2*x+d)^2 := by
  unfold step
  field_simp
  ring

/-- Two upper bounds, obtained by reversing the roles of the sequences,
force a new affine relation one level earlier. -/
theorem backward_affine {x y d e S U : ℚ}
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (he : 0 < e)
    (hrel : step y e = S*step x d+U)
    (h1 : 4*U+e ≤ S*d) (h2 : -4*U+S*d ≤ e) :
    ∃ s u : ℚ, 0 < s ∧ y = s*x+u ∧ 2*u+e = s*d ∧
      s^2*d = S*e ∧ U = step u e := by
  have hc : 4*U+e = S*d := by linarith
  let s := (2*y+e)/(2*x+d)
  let u := y-s*x
  have hn : 0 < 2*x+d := by positivity
  have hh : s*(2*x+d) = 2*y+e := div_mul_cancel₀ _ hn.ne'
  have hu : 2*u+e = s*d := by unfold u; linarith
  have hs : s^2*d = S*e := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn.ne')
    rw [mul_right_comm (s^2), ← mul_pow, hh, ← complete_square x hd.ne',
      ← complete_square y he.ne', hrel]
    linear_combination e*d*hc
  refine ⟨s,u,by unfold s; positivity,by unfold u; ring,hu,hs,?_⟩
  have ht := complete_square u he.ne'
  rw [hu, mul_pow] at ht
  apply mul_left_cancel₀ (by positivity : 4*e ≠ 0)
  linear_combination e*hc - d*hs - ht

/-- The inverse translation follows the first sequence's quadratic map. -/
theorem inverse_shift {s u d e S U : ℚ} (hs : 0 < s) (hd : 0 < d) (he : 0 < e)
    (hu : 2*u+e = s*d) (hS : s^2*d = S*e) (hU : U = step u e) :
    -U/S = step (-u/s) d := by
  have ht : S = s^2*d/e := (eq_div_iff he.ne').mpr hS.symm
  rw [ht, hU]
  unfold step
  field_simp
  linear_combination -u*hu

/-- A nonintegral displacement acquires at least the square of its
previous denominator. -/
theorem square_denominator {z w : ℚ} {q p : ℕ}
    (h : z*(z+q) = w*p) : z.den^2 ∣ w.den := by
  have hc := (z+(q : ℚ)).reduced
  rw [Rat.add_natCast_den] at hc
  have hd : (z*(z+q)).den = z.den^2 := by
    rw [Rat.mul_den, Rat.add_natCast_den, Int.natAbs_mul, Nat.Coprime.gcd_eq_one, Nat.div_one,
      pow_two]
    exact (z.reduced.mul_right z.reduced).mul_left (hc.mul_right hc)
  rw [← hd, h]
  simpa using Rat.mul_den_dvd w (p : ℚ)

theorem power_denominator (z : ℕ → ℚ) (q p : ℕ → ℕ) {n : ℕ}
    (h : ∀ i < n, z i * (z i + q i) = z (i+1) * p i) :
    (z 0).den^(2^n) ∣ (z n).den := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ (2 : ℕ), pow_mul]
    exact (pow_dvd_pow_of_dvd (ih (fun k hk => h k (by omega))) 2).trans
      (square_denominator (h i (by omega)))

end Erdos243.Backward
