module

public import Erdos243.Residues

/-!
# An integral identity for arbitrarily long intervals

A quadratic residue u follows the multiplier a(n)^2 modulo C(n+1).
This includes a product of two linear residues. If u is proportional to the
jumps up to an endpoint e, the proportionality propagates backwards whenever
the relevant cross-products are small. No cancellation modulo C is used.
-/

@[expose] public section

open Filter

namespace Erdos243.Orbit

variable {a : ℕ → ℕ} (s : Orbit a) {u z : ℕ → ℤ}

/-- The quadratic congruences on a finite interval of steps [m,e). -/
def QuadOn (u : ℕ → ℤ) (m e : ℕ) : Prop :=
  ∀ i, m ≤ i → i < e → (s.C (i+1) : ℤ) ∣ u (i+1) - (a i : ℤ)^2 * u i

theorem quadOn_mul {w : ℕ → ℤ} {m e : ℕ}
    (hz : ∀ i, m ≤ i → i < e → (s.C (i+1) : ℤ) ∣ (a i : ℤ) * z i - z (i+1))
    (hw : ∀ i, m ≤ i → i < e → (s.C (i+1) : ℤ) ∣ (a i : ℤ) * w i - w (i+1)) :
    s.QuadOn (fun i => z i * w i) m e := by
  intro i hi he
  obtain ⟨k,hk⟩ := hz i hi he
  obtain ⟨l,hl⟩ := hw i hi he
  refine ⟨-k * w (i+1) - (a i : ℤ) * z i * l, ?_⟩
  dsimp
  linear_combination -w (i+1) * hk - (a i : ℤ) * z i * hl

theorem height_two_step (i : ℕ) :
    (s.C (i+2) : ℤ) = ((a (i+1) : ℤ) + a i) * s.C (i+1) -
      (a i : ℤ)^2 * s.C i := by
  linear_combination s.stepC_int (i+1) - s.stepD_int i - (a i : ℤ) * s.stepC_int i

/-- S and T stand for consecutive values of
C(m) C(n) times the sum of u(i)/(C(i) C(i+1)) for m ≤ i < n. -/
private theorem extend_gram {i m : ℕ} {S T : ℤ}
    (hd : (s.C (i+1) : ℤ) ∣ u (i+1) - (a i : ℤ)^2 * u i)
    (ht : (s.C i : ℤ) * T = (s.C (i+1) : ℤ) * S + (s.C m : ℤ) * u i) :
    ∃ V : ℤ, (s.C (i+1) : ℤ) * V = (s.C (i+2) : ℤ) * T + (s.C m : ℤ) * u (i+1) := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨((a (i+1) : ℤ) + a i) * T - (a i : ℤ)^2 * S + (s.C m : ℤ) * k, ?_⟩
  linear_combination (a i : ℤ)^2 * ht - T * s.height_two_step i - (s.C m : ℤ) * hk

/-- A congruence with an arbitrarily distant endpoint. The interior
relations are exact. Common factors of the heights are allowed. -/
theorem endpoint_dvd {m e : ℕ} (hme : m < e) (hq : s.QuadOn u m e)
    (he : ∀ i, m < i → i < e → u i * s.jump e = u e * s.jump i) :
    (s.C (m+1) : ℤ) ∣ u m * s.jump e - u e * s.jump m := by
  have pair (n : ℕ) (hm : m+1 ≤ n) (hn : n ≤ e) :
      ∃ S T : ℤ,
        (s.C n : ℤ) * T = (s.C (n+1) : ℤ) * S + (s.C m : ℤ) * u n ∧
        (s.C (m+1) : ℤ) * s.jump e * S =
          (s.C n : ℤ) * (s.jump e * u m + (s.C m : ℤ) * u e) -
            (s.C m : ℤ) * s.C (m+1) * u e := by
    induction n, hm using Nat.le_induction with
    | base =>
      obtain ⟨T,ht⟩ := s.extend_gram (S := 0) (T := u m) (m := m)
        (hq m le_rfl hme) (by ring)
      exact ⟨u m,T,ht,by ring⟩
    | succ i hi ih =>
      obtain ⟨S,T,ht,hs⟩ := ih (by omega)
      obtain ⟨V,hv⟩ := s.extend_gram (hq i (by omega) (by omega)) ht
      refine ⟨T,V,hv,?_⟩
      have hp : (s.C i : ℤ) ≠ 0 := by exact_mod_cast (s.posC i).ne'
      apply mul_left_cancel₀ hp
      have hx := he i hi (by omega)
      unfold jump at hx hs ⊢
      linear_combination (s.C (m+1) : ℤ) * ((s.C (e+1) : ℤ) - s.C e) * ht +
        (s.C (i+1) : ℤ) * hs + (s.C m : ℤ) * s.C (m+1) * hx
  obtain ⟨S,T,ht,hs⟩ := pair e hme le_rfl
  refine ⟨T - S - u e, ?_⟩
  have hp : (s.C e : ℤ) ≠ 0 := by exact_mod_cast (s.posC e).ne'
  apply mul_left_cancel₀ hp
  unfold jump at hs ⊢
  linear_combination -(s.C (m+1) : ℤ) * ht - hs

/-- A single bound against the last column suffices, even if the
cross-products between neighbouring columns are large. -/
theorem endpoint_exact {m e : ℕ} (hq : s.QuadOn u m e)
    (ht : ∀ i, m ≤ i → i < e →
      |u i| * |s.jump e| + |u e| * |s.jump i| < (s.C (i+1) : ℤ)) :
    ∀ i, m ≤ i → i ≤ e → u i * s.jump e = u e * s.jump i := by
  have aux (r : ℕ) (i : ℕ) (hi : m ≤ i) (hie : i ≤ e) (hr : e - i ≤ r) :
      u i * s.jump e = u e * s.jump i := by
    induction r generalizing i with
    | zero =>
      have : i = e := by omega
      rw [this]
    | succ k ih =>
      by_cases he : i = e
      · rw [he]
      have hd := s.endpoint_dvd (m := i) (e := e) (u := u) (by omega)
        (fun j hj hje => hq j (hi.trans hj) hje)
        (fun j _ _ => ih j (by omega) (by omega) (by omega))
      apply sub_eq_zero.mp
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      have hb := abs_sub (u i * s.jump e) (u e * s.jump i)
      rw [abs_mul, abs_mul] at hb
      have hl := hb.trans_lt (ht i hi (by omega))
      rw [Int.abs_eq_natAbs] at hl
      omega
  exact fun i hi hie => aux (e-i) i hi hie le_rfl

/-- Uniform in both the sequence and the length of the interval. The
normalisation by C(e) is what makes this useful for long proportional runs. -/
theorem eventually_endpoint_exact (K : ℕ) :
    ∀ᶠ m in atTop, ∀ e ≥ m, ∀ u : ℕ → ℤ, s.QuadOn u m e →
      (∀ i, m ≤ i → i ≤ e → |u i| * (s.C e : ℤ) ≤ (K : ℤ) * s.C i) →
      ∀ i, m ≤ i → i ≤ e → u i * s.jump e = u e * s.jump i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (s.small (4*K+2))
  filter_upwards [eventually_ge_atTop N] with m hm
  intro e he u hq hu
  apply s.endpoint_exact hq
  intro i hi hie
  have hp : (0 : ℤ) < s.C e := by exact_mod_cast s.posC e
  have hi0 : (0 : ℤ) < s.C i := by exact_mod_cast s.posC i
  have hk : (0 : ℤ) ≤ K := Int.natCast_nonneg _
  have small (j : ℕ) (hj : m ≤ j) :
      (4*(K : ℤ)+2) * |s.jump j| < (s.C j : ℤ) := by
    have H := hN j (hm.trans hj)
    change (↑(4*K+2 : ℕ) : ℤ) * |s.jump j| < s.C j at H
    push_cast at H
    exact H
  have heu : |u e| ≤ (K : ℤ) :=
    le_of_mul_le_mul_right (hu e he le_rfl) hp
  have term : 4 * (|u i| * |s.jump e|) < (s.C i : ℤ) := by
    apply lt_of_mul_lt_mul_right _ hp.le
    have hb := mul_le_mul_of_nonneg_right (hu i hi hie.le) (abs_nonneg (s.jump e))
    have hc := mul_lt_mul_of_pos_right (small e he) hi0
    linarith [mul_nonneg (abs_nonneg (s.jump e)) hi0.le]
  have hdiff : (s.C i : ℤ) - s.C (i+1) ≤ |s.jump i| := by
    simpa [jump] using neg_le_abs (s.jump i)
  linarith [small i hi, mul_le_mul_of_nonneg_right heu (abs_nonneg (s.jump i)),
    mul_nonneg hk (abs_nonneg (s.jump i)), Int.natCast_nonneg (s.C (i+1))]

/-- Application to the integer coefficients of proportional vectors. -/
theorem eventually_square_block (K : ℕ) :
    ∀ᶠ m in atTop, ∀ e ≥ m, ∀ w : ℕ → ℤ,
      (∀ i, m ≤ i → i < e → (s.C (i+1) : ℤ) ∣ (a i : ℤ) * w i - w (i+1)) →
      (∀ i, m ≤ i → i ≤ e → w i ^ 2 * (s.C e : ℤ) ≤ (K : ℤ) * s.C i) →
      ∀ i, m ≤ i → i ≤ e → w i ^ 2 * s.jump e = w e ^ 2 * s.jump i := by
  filter_upwards [s.eventually_endpoint_exact K] with m hm
  intro e he w hw hb i hi hie
  have hq := s.quadOn_mul hw hw
  have hd : ∀ j, m ≤ j → j ≤ e →
      |w j * w j| * (s.C e : ℤ) ≤ (K : ℤ) * s.C j := by
    intro j hj hje
    rw [← sq, abs_of_nonneg (sq_nonneg _)]
    exact hb j hj hje
  simpa only [sq] using hm e he _ hq hd i hi hie

/-- A common factor divides the quotient of a lifted 2-by-2 determinant.
The multiplier v allows a fixed denominator in a rational representation. -/
theorem common_dvd_discriminant {n g : ℕ} {v z r : ℤ}
    (hc : g ∣ s.C n) (hd : g ∣ s.D n)
    (hz : (s.C (n+1) : ℤ) ∣ v * (a n : ℤ) * s.jump n - z)
    (he : v^2 * s.jump n * s.jump (n+1) - z^2 = (s.C (n+1) : ℤ) * r) :
    (g : ℤ) ∣ r := by
  have hc' : (g : ℤ) ∣ (s.C (n+1) : ℤ) := by
    exact_mod_cast (s.common_persists (Nat.le_succ n) hc hd).1
  have hj : (g : ℤ) ∣ s.jump n := by
    exact dvd_sub hc' (by exact_mod_cast hc)
  obtain ⟨k,hk⟩ := hz
  let f : ℤ := (a n : ℤ)^2 - a n + 1 - a (n+1)
  have heq : r = s.jump n * (2 * v * (a n : ℤ) * k - v^2 * f) -
      (s.C (n+1) : ℤ) * k^2 := by
    have hp : (s.C (n+1) : ℤ) ≠ 0 := by exact_mod_cast (s.posC (n+1)).ne'
    apply mul_left_cancel₀ hp
    unfold f
    rw [s.jump_identity n] at he
    linear_combination -he + (v * (a n : ℤ) * s.jump n + z - (s.C (n+1) : ℤ) * k) * hk
  rw [heq]
  exact dvd_sub (dvd_mul_of_dvd_left hj _) (dvd_mul_of_dvd_left hc' _)

/-- It suffices to find nonzero bounded quotients at unbounded indices. -/
theorem common_bound_of_discriminants {B : ℕ}
    (h : ∃ᶠ n in atTop, ∃ v z r : ℤ,
      (s.C (n+1) : ℤ) ∣ v * (a n : ℤ) * s.jump n - z ∧
      v^2 * s.jump n * s.jump (n+1) - z^2 = (s.C (n+1) : ℤ) * r ∧
      r ≠ 0 ∧ r.natAbs ≤ B)
    {i g : ℕ} (hc : g ∣ s.C i) (hd : g ∣ s.D i) : g ≤ B := by
  obtain ⟨n,hin,_,_,r,hz,he,hr,hB⟩ := frequently_atTop.mp h i
  obtain ⟨hc',hd'⟩ := s.common_persists hin hc hd
  have ht := s.common_dvd_discriminant hc' hd' hz he
  have ht' : g ∣ r.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr ht
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hr) ht').trans hB

end Erdos243.Orbit
