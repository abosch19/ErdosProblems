module

public import Erdos243.Records
public import Erdos243.SmallPrime
public import Erdos243.Companion

/-!
# An unconditional restriction on record steps

If the sum of the excess costs for rises above two is bounded by a constant
times the square root of the reduced numerator record, the sequence is
eventually Sylvester. No assumption is made about cancellation factors.
-/

@[expose] public section

open Filter

namespace Erdos243

private theorem product_or_small {E R L Y : ℕ} (hL : 0 < L) (he : E^2 ≤ L * R) :
    Y * E ≤ R ∨ E < L * Y := by
  by_cases h : L * Y ≤ E
  · left
    apply le_of_mul_le_mul_left _ hL
    rw [← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ h) (by rwa [← pow_two])
  · exact Or.inr (by omega)

private theorem controlled_record {R A P E L : ℕ} (hp : 0 < P) (hL : 0 < L)
    (hr : R ≤ A + 2 * P * (E+1)) (ha : A ≤ 32 * P^2) (he : E^2 ≤ L * R) :
    R ≤ (70 + 8*L) * P^2 := by
  have hp2 : P ≤ P^2 := by nlinarith
  rcases product_or_small (Y := 4*P) hL he with h | h
  · nlinarith [Nat.zero_le (L * P^2)]
  · have hh := Nat.mul_le_mul_left (2*P) h.le
    nlinarith

namespace Orbit
variable {a : ℕ → ℕ} (s : Orbit a)

theorem linear_record {n L : ℕ} (hL : 0 < L) (he : s.excess 2 n ^ 2 ≤ L * s.record n) :
    s.record n ≤ 2 * s.record 0 + 4*n + 2*L := by
  have hr := s.record_bound 2 n
  rcases product_or_small (Y := 2) hL he with h | h <;> omega

theorem survives_step {P n K : ℕ} (hP : Nat.Prime P)
    (hd : P ∣ a n ∨ P ∣ s.v n) (hr : s.record n ≤ K * P^2)
    (hq : s.q n ≤ 2 * s.p n) (hp : 2*K < s.p (n+1)) :
    P ∣ s.v (n+1) := by
  by_contra hl
  have hk := Nat.le_of_dvd (s.posk n) (s.square_dvd_of_loss hP hd hl)
  have hc : 2 * (K * P^2) < s.q n := by
    calc
      _ = P^2 * (2*K) := by ring
      _ < P^2 * s.p (n+1) := (Nat.mul_lt_mul_left (pow_pos hP.pos 2)).mpr hp
      _ ≤ s.q n := Nat.mul_le_mul_right _ hk
  have h := s.le_record n
  omega

/-- A prime too large relative to the record would persist forever. -/
theorem persists_large {L i P : ℕ} (hL : 0 < L)
    (h : ∀ n ≥ i, s.excess 2 n ^ 2 ≤ L * s.record n ∧
        s.q n ≤ 2 * s.p n ∧ 2*(70+8*L) < s.p (n+1))
    (hP : Nat.Prime P) (hp2 : 2 < P) (ha : P ∣ a i)
    (hr : s.record i ≤ 16 * P^2) :
    ∀ n ≥ i+1, s.record n ≤ (70+8*L) * P^2 := by
  have hco : Nat.Coprime 2 P := (hP.coprime_iff_not_dvd.mpr (by
    intro hd
    exact hp2.not_ge (Nat.le_of_dvd (by decide : 0 < 2) hd))).symm
  have hstart : s.record (i+1) ≤ 32 * P^2 := by
    have hq := (h i le_rfl).2.1
    have hp := s.le_record i
    have hnext := s.p_next_le_q i
    rw [record_step]
    omega
  have bound (n : ℕ) (hn : i+1 ≤ n) (hd : ∀ j, i+1 ≤ j → j ≤ n → P ∣ s.v j) :
      s.record n ≤ (70+8*L) * P^2 := by
    refine controlled_record hP.pos hL ?_ hstart (h n (by omega)).1
    have hb := s.one_prime_bound hn hP.one_lt hco hd
    have hm := Nat.mul_le_mul_left (2 * P)
      (show s.excess 2 n - s.excess 2 (i+1) + 1 ≤ s.excess 2 n + 1 by omega)
    omega
  have every (n : ℕ) (hn : i+1 ≤ n) : ∀ j, i+1 ≤ j → j ≤ n → P ∣ s.v j := by
    induction n, hn using Nat.le_induction with
    | base =>
      intro j hj hj'
      rw [show j = i+1 by omega]
      have hi := h i le_rfl
      exact s.survives_step hP (Or.inl ha)
        (le_trans hr (Nat.mul_le_mul_right (P^2) (by omega : 16 ≤ 70+8*L))) hi.2.1 hi.2.2
    | succ n hn ih =>
      intro j hj hj'
      by_cases hjn : j ≤ n
      · exact ih j hj hjn
      · rw [show j = n+1 by omega]
        have ht := h n (by omega)
        exact s.survives_step hP (Or.inr (ih n hn le_rfl)) (bound n hn ih) ht.2.1 ht.2.2
  exact fun n hn => bound n hn (every n hn)

/-- The square-root criterion only counts rises that set new records. -/
theorem sylvester_of_record_excess (ha : StrictMono a) {L : ℕ}
    (hex : ∀ᶠ n in atTop, s.excess 2 n ^ 2 ≤ L * s.record n) :
    Sylvester a := by
  by_contra hu
  let A := L+1
  have hA : 0 < A := Nat.succ_pos _
  have hx : ∀ᶠ n in atTop, s.excess 2 n ^ 2 ≤ A * s.record n ∧
      s.q n ≤ 2 * s.p n ∧ 2*(70+8*A) < s.p (n+1) := by
    filter_upwards [hex, s.small_q, (tendsto_add_atTop_nat 1).eventually
      (s.reduced_escapes hu (2*(70+8*A)))] with n he hq hp
    exact ⟨le_trans he (Nat.mul_le_mul_right _ (Nat.le_succ _)), hq, hp⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (hx.and (s.slow_C.and (tendsto_atTop.mp ha.tendsto_atTop 2)))
  let B := s.C m + s.record 0 + m + A + 2
  have hB : s.C m ≤ B := by unfold B; omega
  obtain ⟨i,hi,hi',hf⟩ := s.large_factors (fun j hj => (hm j hj).2.1) hB
  have hmi := hm i hi
  obtain ⟨P,hP,hpa⟩ := Nat.exists_prime_and_dvd (show a i ≠ 1 by have := hmi.2.2; omega)
  have hp := hf P hP hpa
  have hp2 : 2 < P := by unfold B at hp; omega
  have hri : s.record i ≤ 16*P^2 := by
    have h1 := s.linear_record hA hmi.1.1
    have h2 : 2*s.record 0 + 4*m + 2*A ≤ 4*B := by unfold B; omega
    have h3 : 4*B ≤ (2*B)^2 := by nlinarith [show 1 ≤ B by unfold B; omega]
    have h4 := Nat.pow_le_pow_left hp.le 2
    omega
  have hb := s.persists_large hA (fun n hn => (hm n (hi.trans hn)).1) hP hp2 hpa hri
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop (i+1)).and
    (s.reduced_escapes hu ((70+8*A)*P^2))).exists
  exact hs.not_ge (le_trans (s.le_record n) (hb n hn))

theorem sylvester_of_record_twos (ha : StrictMono a)
    (ht : ∀ᶠ n in atTop, s.record n < s.p (n+1) → s.p (n+1) ≤ s.p n + 2) :
    Sylvester a := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp ht
  have hc (n : ℕ) (hn : m ≤ n) : s.excess 2 n = s.excess 2 m := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [excess_step, ih]
      have h := hm n hn
      unfold cost
      rw [record_step]
      omega
  apply s.sylvester_of_record_excess ha (L := s.excess 2 m ^ 2)
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [hc n hn]
  exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (s.posp n) (s.le_record n))

end Orbit

namespace Hypotheses
variable {a : ℕ → ℕ} (h : Hypotheses a)

noncomputable def tailOrbit : Orbit a := h.exists_orbit.choose

/-- The numerators and denominators used by the criterion really represent
the reciprocal tails in lowest terms, with positive denominator. -/
theorem reduced_tail (n : ℕ) :
    0 < h.tailOrbit.v n ∧ (h.tailOrbit.p n).Coprime (h.tailOrbit.v n) ∧
      (h.tailOrbit.p n : ℝ) / h.tailOrbit.v n = tail a n := by
  obtain ⟨_,_,_,hc⟩ := h.exists_orbit.choose_spec
  let s := h.tailOrbit
  have he : (s.C n : ℝ) = s.D n * tail a n := hc n
  rw [← s.G_mul_p, ← s.G_mul_v, Nat.cast_mul, Nat.cast_mul, mul_assoc] at he
  have hg : (0 : ℝ) < s.G n := by exact_mod_cast s.posG n
  have hv : (0 : ℝ) < s.v n := by exact_mod_cast s.posv n
  refine ⟨s.posv n, s.reduced n, (div_eq_iff hv.ne').mpr ?_⟩
  rw [mul_comm]
  exact mul_left_cancel₀ hg.ne' he

theorem sylvester_iff_record_excess :
    Sylvester a ↔ ∃ L : ℕ, ∀ᶠ n in atTop,
      h.tailOrbit.excess 2 n ^ 2 ≤ L * h.tailOrbit.record n := by
  let s := h.tailOrbit
  constructor
  · intro hs
    obtain ⟨q,_,hd,hc⟩ := h.exists_orbit.choose_spec
    obtain ⟨m,hm⟩ := eventually_atTop.mp (h.eventually_constant_numerator hs s hd hc)
    have hcost (n : ℕ) (hn : m ≤ n) : s.cost 2 n = 0 := by
      have hq : s.q n = s.p n := by
        apply Nat.eq_of_mul_eq_mul_left (s.posG n)
        rw [s.G_mul_q, s.G_mul_p, hm n hn]
      have hp := s.p_next_le_q n
      unfold Orbit.cost
      omega
    have hex (n : ℕ) (hn : m ≤ n) : s.excess 2 n = s.excess 2 m := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => rw [s.excess_step, ih, hcost n hn, add_zero]
    refine ⟨s.excess 2 m ^ 2, ?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    change s.excess 2 n ^ 2 ≤ s.excess 2 m ^ 2 * s.record n
    rw [hex n hn]
    exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (s.posp n) (s.le_record n))
  · rintro ⟨L,hL⟩
    exact s.sylvester_of_record_excess h.increasing hL

end Hypotheses

end Erdos243
