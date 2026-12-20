module

public import Erdos243.Backward

/-!
# Consecutive affine relations without cancellation

This file handles the arithmetic after the reverse steps. It uses no
assumption about bounds on the heights of integer points.
-/

@[expose] public section

namespace Erdos243.Backward

variable {a b : ℕ → ℕ} (x : Orbit a) (y : Orbit b)

/-- Reduced rational coordinates for an inverse reciprocal tail and the
ratio of successive integral heights. -/
def invTail (i : ℕ) : ℚ := (x.v i : ℚ) / x.p i
def rate (i : ℕ) : ℚ := (x.q i : ℚ) / x.p i

theorem invTail_pos (i : ℕ) : 0 < invTail x i :=
  div_pos (by exact_mod_cast x.posv i) (by exact_mod_cast x.posp i)

theorem rate_pos (i : ℕ) : 0 < rate x i :=
  div_pos (by exact_mod_cast x.posq i) (by exact_mod_cast x.posp i)

theorem term_eq (i : ℕ) : (a i : ℚ) = invTail x i + rate x i := by
  have hp : (x.p i : ℚ) ≠ 0 := by exact_mod_cast (x.posp i).ne'
  unfold invTail rate
  rw [← add_div, eq_div_iff hp, add_comm]
  exact_mod_cast (x.reduced_step i).symm

theorem invTail_step (i : ℕ) : invTail x (i+1) = step (invTail x i) (rate x i) := by
  have hp : (0 : ℚ) < x.p i := by exact_mod_cast x.posp i
  have hn : (0 : ℚ) < x.p (i+1) := by exact_mod_cast x.posp (i+1)
  have hk : (0 : ℚ) < x.k i := by exact_mod_cast x.posk i
  have he : (x.k i : ℚ)*x.v (i+1) = a i*(x.v i : ℚ) := by
    exact_mod_cast x.reduced_denominator i
  rw [term_eq x i] at he
  unfold invTail rate step at *
  rw [Orbit.q, Nat.cast_mul] at he ⊢
  field_simp at he ⊢
  linarith

theorem scaled_shift {u U : ℚ} (i : ℕ) (h : U = step u (rate x i)) :
    (x.p i*u)*((x.p i : ℚ)*u+x.q i) = (x.p (i+1)*U)*((x.p i*x.k i : ℕ) : ℚ) := by
  have hp : (0 : ℚ) < x.p i := by exact_mod_cast x.posp i
  have hn : (0 : ℚ) < x.p (i+1) := by exact_mod_cast x.posp (i+1)
  have hk : (0 : ℚ) < x.k i := by exact_mod_cast x.posk i
  rw [h, step, rate, Orbit.q]
  push_cast
  field_simp
  ring

theorem coprime_at_step {i : ℕ} (hk : x.k i = 1) : (x.v i).Coprime (x.q i) := by
  have hv : x.v i ∣ x.v (i+1) := by
    have hh := x.reduced_denominator i
    rw [hk, one_mul] at hh
    exact ⟨a i,hh.trans (mul_comm _ _)⟩
  rw [Orbit.q,hk,one_mul]
  exact (x.reduced (i+1)).symm.of_dvd_left hv

private theorem integral_of_two_products {v q : ℕ} (hc : v.Coprime q)
    {r : ℚ} {m n : ℤ} (hm : r*v = m) (hn : r*q = n) : r.den = 1 := by
  obtain ⟨u,w,hw⟩ := hc.isCoprime
  have hw' : (u : ℚ)*v+(w : ℚ)*q=1 := by exact_mod_cast hw
  have he : r = ((u*m+w*n : ℤ) : ℚ) := by
    push_cast
    rw [← hm, ← hn]
    linear_combination -r * hw'
  rw [he]
  exact Rat.den_intCast _

/-- At a step without cancellation the scaled slope has no denominator. -/
theorem integral_slope {i j : ℕ} {s u : ℚ}
    (hk : x.k i = 1) (h : invTail y j = s*invTail x i+u)
    (hu : 2*u+rate y j = s*rate x i)
    (hZ : ((y.p j : ℚ)*u).den = 1) :
    (s*y.p j/x.p i).den = 1 := by
  let z := ((y.p j : ℚ)*u).num
  have hz : (z : ℚ) = y.p j*u := (Rat.den_eq_one_iff _).mp hZ
  have hp : (0 : ℚ) < x.p i := by exact_mod_cast x.posp i
  have hq : (0 : ℚ) < y.p j := by exact_mod_cast y.posp j
  apply integral_of_two_products (coprime_at_step x hk)
    (m := (y.v j : ℤ)-z) (n := (y.q j : ℤ)+2*z)
  · push_cast
    rw [hz]
    unfold invTail at h
    field_simp at h ⊢
    linarith
  · push_cast
    rw [hz]
    unfold rate at hu
    field_simp at hu ⊢
    linarith

/-- Both translations are integral in the respective reduced scales. -/
structure Match (i j : ℕ) (s u : ℚ) : Prop where
  positive : 0 < s
  relation : invTail y j = s*invTail x i+u
  centered : 2*u+rate y j = s*rate x i
  forward : ((y.p j : ℚ)*u).den = 1
  backward : ((x.p i : ℚ)*(-u/s)).den = 1

variable {x y}

theorem Match.slope {i j : ℕ} {s u : ℚ} (h : Match x y i j s u)
    (hx : x.k i = 1) (hy : y.k j = 1) : s * y.p j = (x.p i : ℚ) := by
  let r := s * y.p j / x.p i
  have hp : (0 : ℚ) < x.p i := by exact_mod_cast x.posp i
  have hq : (0 : ℚ) < y.p j := by exact_mod_cast y.posp j
  have hs := h.positive
  have hr : 0 < r := by unfold r; positivity
  have hi : r.den = 1 := integral_slope x y hx h.relation h.centered h.forward
  have hi' : r⁻¹.den = 1 := by
    have he : r⁻¹ = s⁻¹ * x.p i / y.p j := by unfold r; field_simp
    rw [he]
    apply integral_slope y x hy _ _ h.backward
    · rw [h.relation]
      field_simp
      ring
    · field_simp
      linarith [h.centered]
  rw [Rat.den_inv_of_ne_zero hr.ne'] at hi'
  have hn : 0 < r.num := Rat.num_pos.mpr hr
  have hu : r.num = 1 := by omega
  have he : r = 1 := by
    have ht := Rat.intCast_num_of_den_eq_one hi
    rw [hu, Int.cast_one] at ht
    exact ht.symm
  simpa only [one_mul] using (div_eq_iff hp.ne').mp he

/-- Consecutive matches away from cancellations force slope one. -/
theorem Match.slope_one {i j : ℕ} {s u S U : ℚ} (h : Match x y i j s u)
    (h' : Match x y (i+1) (j+1) S U)
    (hx : x.k i = 1) (hy : y.k j = 1) (hx' : x.k (i+1) = 1) (hy' : y.k (j+1) = 1)
    (he : s^2*rate x i = S*rate y j) : s = 1 := by
  have hp : (0 : ℚ) < x.p i := by exact_mod_cast x.posp i
  have hq : (0 : ℚ) < y.p j := by exact_mod_cast y.posp j
  have ht : (0 : ℚ) < x.p (i+1) := by exact_mod_cast x.posp (i+1)
  have hh := h.slope hx hy
  have hh' := h'.slope hx' hy'
  unfold rate at he
  rw [Orbit.q, Orbit.q,hx,hy,one_mul,one_mul] at he
  field_simp at he
  apply mul_right_cancel₀ (mul_ne_zero hp.ne' ht.ne')
  linear_combination he - s * (x.p (i+1) : ℚ) * hh + (x.p i : ℚ) * hh'

private theorem nat_equal {i j : ℕ} (h₁ : (i : ℚ) < j+1) (h₂ : (j : ℚ) < i+1) :
    i = j := by
  have h1 : i < j+1 := by exact_mod_cast h₁
  have h2 : j < i+1 := by exact_mod_cast h₂
  omega

theorem Match.coincide {i j : ℕ} {u : ℚ} (h : Match x y i j 1 u)
    (hgap : |rate x i - rate y j| < 2) :
    a i = b j ∧ invTail x i = invTail y j ∧ rate x i = rate y j := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hgap
  have ha := term_eq x i
  have hb := term_eq y j
  have hc := h.centered
  have hr := h.relation
  have he : a i = b j := nat_equal (by linarith) (by linarith)
  rw [he] at ha
  exact ⟨he,by linarith,by linarith⟩

/-- Equal inverse tails determine all later terms whenever the two rates
differ by strictly less than one. -/
theorem continue_equal {i j : ℕ} (h : invTail x i = invTail y j)
    (hgap : ∀ k : ℕ, |rate x (i+k)-rate y (j+k)| < 1) :
    ∀ k : ℕ, a (i+k) = b (j+k) := by
  have advance (k : ℕ) (he : invTail x (i+k) = invTail y (j+k)) :
      a (i+k) = b (j+k) ∧ invTail x (i+(k+1)) = invTail y (j+(k+1)) := by
    obtain ⟨hl,hu⟩ := abs_lt.mp (hgap k)
    have ha := term_eq x (i+k)
    have hb := term_eq y (j+k)
    have hh : a (i+k) = b (j+k) := nat_equal (by linarith) (by linarith)
    rw [hh] at ha
    have hr : rate x (i+k) = rate y (j+k) := by linarith
    refine ⟨hh,?_⟩
    rw [← add_assoc, ← add_assoc, invTail_step, invTail_step, he, hr]
  have same (k : ℕ) : invTail x (i+k) = invTail y (j+k) := by
    induction k with
    | zero => exact h
    | succ k ih => exact (advance k ih).2
  exact fun k => (advance k (same k)).1

theorem equal_tails_of_matches {i j : ℕ} {s u S U : ℚ} (h : Match x y i j s u)
    (h' : Match x y (i+1) (j+1) S U)
    (hx : x.k i = 1) (hy : y.k j = 1) (hx' : x.k (i+1) = 1) (hy' : y.k (j+1) = 1)
    (he : s^2*rate x i = S*rate y j)
    (hgap : ∀ k : ℕ, |rate x (i+k)-rate y (j+k)| < 1) :
    ∀ k : ℕ, a (i+k) = b (j+k) := by
  have h1 := h.slope_one h' hx hy hx' hy' he
  subst s
  have hi : |rate x i - rate y j| < 2 := (hgap 0).trans (by norm_num)
  exact continue_equal (h.coincide hi).2.1 hgap

/-- If every pair of adjacent steps loses a factor in one of the two
orbits, their common divisors grow by at least two per pair. -/
theorem clean_pair {i j m : ℕ}
    (h : x.G (i+2*m) * y.G (j+2*m) < 2^m) :
    ∃ k, k+1 < 2*m ∧ x.k (i+k) = 1 ∧ y.k (j+k) = 1 ∧
        x.k (i+k+1) = 1 ∧ y.k (j+k+1) = 1 := by
  by_contra! hbad
  have lower (r : ℕ) (hr : r ≤ m) : 2^r ≤ x.G (i+2*r) * y.G (j+2*r) := by
    induction r with
    | zero =>
      rw [pow_zero]
      exact Nat.mul_pos (x.posG _) (y.posG _)
    | succ r ih =>
      let I := i+2*r
      let J := j+2*r
      have hh := hbad (2*r) (by omega)
      have hd : 2 ≤ x.k I*y.k J*(x.k (I+1)*y.k (J+1)) := by
        have h1 := x.posk I
        have h2 := y.posk J
        have h3 := x.posk (I+1)
        have h4 := y.posk (J+1)
        have h5 := Nat.mul_pos (Nat.mul_pos h1 h2) (Nat.mul_pos h3 h4)
        by_contra! ht
        have he : x.k I*y.k J*(x.k (I+1)*y.k (J+1)) = 1 := by omega
        have both {u v : ℕ} (ht : u*v = 1) : u = 1 ∧ v = 1 := by
          exact ⟨Nat.dvd_one.mp ⟨v,ht.symm⟩,
            Nat.dvd_one.mp ⟨u,ht.symm.trans (mul_comm _ _)⟩⟩
        obtain ⟨hleft,hright⟩ := both he
        exact hh (both hleft).1 (both hleft).2 (both hright).1 (both hright).2
      rw [pow_succ, show i+2*(r+1) = I+1+1 by unfold I; omega,
        show j+2*(r+1) = J+1+1 by unfold J; omega]
      calc
        _ ≤ x.G I*y.G J*(x.k I*y.k J*(x.k (I+1)*y.k (J+1))) :=
          Nat.mul_le_mul (ih (by omega)) hd
        _ = _ := by
          rw [← x.G_mul_k (I+1), ← y.G_mul_k (J+1), ← x.G_mul_k I, ← y.G_mul_k J]
          ring
  exact h.not_ge (lower m le_rfl)

private theorem small_den {N L k : ℕ} (hL : k+L ≤ N)
    {z : ℕ → ℚ} (p q : ℕ → ℕ)
    (h : ∀ i < N, z i * (z i + q i) = z (i+1) * p i)
    (he : (z N).den < 2^(2^L)) : (z k).den = 1 := by
  have hd : (z k).den^(2^(N-k)) ∣ (z N).den := by
    have hh := power_denominator (fun i => z (k+i)) (fun i => q (k+i))
        (fun i => p (k+i)) (n := N-k) (fun i hi => by
          rw [← add_assoc]
          exact h (k+i) (by omega))
    simpa only [add_zero, Nat.add_sub_of_le (show k ≤ N by omega)] using hh
  have ht := Nat.le_of_dvd (z N).den_pos hd
  have hp := (z k).den_pos
  by_contra hne
  apply he.not_ge
  calc
    _ ≤ 2^(2^(N-k)) := Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ (z k).den^(2^(N-k)) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := ht

/-- Finite form of the arithmetic rigidity argument. Given a chain of
affine relations satisfying the exact reverse-step identities, the two
endpoint denominator bounds and the cancellation bound suffice. -/
theorem window {i j m L N : ℕ} (s u : ℕ → ℚ)
    (hlen : 2*m+L ≤ N)
    (hG : x.G (i+2*m) * y.G (j+2*m) < 2^m)
    (hgap : ∀ k : ℕ, |rate x (i+k)-rate y (j+k)| < 1)
    (hs : ∀ k < N, 0 < s k)
    (hrel : ∀ k < N, invTail y (j+k) = s k*invTail x (i+k)+u k)
    (hc : ∀ k < N, 2*u k+rate y (j+k) = s k*rate x (i+k))
    (hstep : ∀ k < N, (s k)^2*rate x (i+k) = s (k+1)*rate y (j+k))
    (hu : ∀ k < N, u (k+1) = step (u k) (rate y (j+k)))
    (hz : ((y.p (j+N) : ℚ)*u N).den < 2^(2^L))
    (hw : ((x.p (i+N) : ℚ)*(-u N/s N)).den < 2^(2^L)) :
    ∀ n ≥ 2*m, a (i+n) = b (j+n) := by
  let Z := fun k => (y.p (j+k) : ℚ)*u k
  let W := fun k => (x.p (i+k) : ℚ)*(-u k/s k)
  have hz' (k : ℕ) (hk : k < N) : Z k * (Z k + y.q (j+k)) =
      Z (k+1) * ((y.p (j+k)*y.k (j+k) : ℕ) : ℚ) := by
    unfold Z
    rw [← add_assoc]
    exact scaled_shift y (j+k) (hu k hk)
  have hw' (k : ℕ) (hk : k < N) : W k * (W k + x.q (i+k)) =
      W (k+1) * ((x.p (i+k)*x.k (i+k) : ℕ) : ℚ) := by
    unfold W
    rw [← add_assoc]
    exact scaled_shift x (i+k) (inverse_shift (hs k hk) (rate_pos x _) (rate_pos y _)
      (hc k hk) (hstep k hk) (hu k hk))
  have match_at (k : ℕ) (hk : k < 2*m) : Match x y (i+k) (j+k) (s k) (u k) := by
    have ht : k < N := by omega
    exact ⟨hs k ht,hrel k ht,hc k ht,
      small_den (z := Z) (L := L) (N := N) (by omega)
        (fun t => y.p (j+t)*y.k (j+t)) (fun t => y.q (j+t)) hz' hz,
      small_den (z := W) (L := L) (N := N) (by omega)
        (fun t => x.p (i+t)*x.k (i+t)) (fun t => x.q (i+t)) hw' hw⟩
  obtain ⟨k,hk,hx,hy,hx',hy'⟩ := clean_pair hG
  have h1 := match_at k (by omega)
  have h2 := match_at (k+1) hk
  rw [← add_assoc, ← add_assoc] at h2
  have he := equal_tails_of_matches h1 h2 hx hy hx' hy' (hstep k (by omega))
    (fun r => by rw [add_assoc,add_assoc]; exact hgap (k+r))
  intro n hn
  simpa only [add_assoc, Nat.add_sub_of_le (show k ≤ n by omega)] using he (n-k)

end Erdos243.Backward
