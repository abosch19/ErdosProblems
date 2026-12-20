module

public import Erdos243.Reduced

/-!
# Record crossings with reduced numerators

Only steps setting new records are charged. If a record rises by `d` after
a jump of size `J`, we charge `min d (J - K)` with natural subtraction.
The estimates apply to arbitrary intervening drops.
-/

@[expose] public section

namespace Erdos243

/-- Some number strictly above `x` in the next `M` positions has the chosen residue. -/
theorem next_residue (x r M : ℕ) (hM : 0 < M) :
    ∃ b, x < b ∧ b ≤ x + M ∧ b ≡ r [MOD M] := by
  let b := r % M + M * (x / M)
  have he := Nat.mod_add_div x M
  have hx := Nat.mod_lt x hM
  have hr := Nat.mod_lt r hM
  have hb : b ≡ r [MOD M] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.mod_modEq r M)
  by_cases h : x < b
  · exact ⟨b, h, by unfold b; omega, hb⟩
  · exact ⟨b + M, by unfold b; omega, by omega, Nat.add_modulus_modEq_iff.mpr hb⟩

/-- At an odd forbidden height a rise by two would have two even endpoints. -/
theorem crossing_two {x y u : ℕ} (h : x.Coprime y) (hu : ¬ 2 ∣ u)
    (hx : x < u) (hy : u < y) : x + 2 < y := by
  by_contra! hle
  have he := Nat.eq_one_of_dvd_coprimes (k := 2) h (by omega) (by omega)
  omega

/-- When `u` is divisible by six, avoiding `u - 1` and `u + 1` forces a
rise by at least five at the first crossing of `u`. -/
theorem crossing_four {x y u : ℕ} (h : x.Coprime y) (hu : 6 ∣ u)
    (hx : x+1 < u) (hy : u ≤ y) (hne : y ≠ u+1) : x + 4 < y := by
  by_contra! hle
  by_cases he : x + 3 = u ∧ y = u
  · have hc := Nat.eq_one_of_dvd_coprimes (k := 3) h (by omega) (by omega)
    omega
  · have hc := Nat.eq_one_of_dvd_coprimes (k := 2) h (by omega) (by omega)
    omega

namespace Orbit

variable {a : ℕ → ℕ} (s : Orbit a)

def record : ℕ → ℕ
  | 0 => s.p 0
  | n+1 => max (record n) (s.p (n+1))

def cost (K n : ℕ) : ℕ :=
  min (s.record (n+1) - s.record n) (s.p (n+1) - (s.p n + K))

def excess (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => excess K n + s.cost K n

theorem le_record (n : ℕ) : s.p n ≤ s.record n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

theorem record_step (n : ℕ) : s.record (n+1) = max (s.record n) (s.p (n+1)) :=
  rfl

theorem excess_step (K n : ℕ) :
    s.excess K (n+1) = s.excess K n + s.cost K n := rfl

theorem cost_lower (K n : ℕ) : s.record (n+1) ≤ s.record n + K + s.cost K n := by
  have hp := s.le_record n
  unfold cost
  rw [record_step]
  omega

theorem record_bound (K n : ℕ) : s.record n ≤ s.record 0 + K * n + s.excess K n := by
  induction n with
  | zero => simp [excess]
  | succ n ih =>
    have h := s.cost_lower K n
    rw [excess_step, Nat.mul_succ]
    omega

/-- Summing the cost of crossing a periodic set of levels. -/
theorem periodic_bound {m N K M r : ℕ} (hN : m ≤ N) (hM : K < M)
    (hcross : ∀ i, m ≤ i → i < N → ∀ u, u ≡ r [MOD M] → s.p i < u →
      u ≤ s.p (i+1) → s.p i + K < s.p (i+1)) :
    s.record N < s.record m + M * (s.excess K N - s.excess K m + 1) := by
  obtain ⟨b,hb,hb',hr⟩ := next_residue (s.record m) r M (by omega)
  have aux (n : ℕ) (h : m ≤ n) (h' : n ≤ N) :
      s.record n < b + M * (s.excess K n - s.excess K m) ∧ s.excess K m ≤ s.excess K n := by
    induction n, h using Nat.le_induction with
    | base => simpa
    | succ i hi ih =>
      obtain ⟨hile,hie⟩ := ih (by omega)
      let u := b + M * (s.excess K i - s.excess K m)
      have hr' : u ≡ r [MOD M] := Nat.add_modulus_mul_modEq_iff.mpr hr
      have hru : s.record i < u := hile
      have hp := s.le_record i
      rw [excess_step, show s.excess K i + s.cost K i - s.excess K m =
        s.excess K i - s.excess K m + s.cost K i by omega, mul_add, ← add_assoc]
      refine ⟨?_, by omega⟩
      change s.record (i+1) < u + M * s.cost K i
      rw [record_step]
      by_cases hc : u ≤ s.p (i+1)
      · have hj := hcross i hi (by omega) u hr' (by omega) hc
        have hpos : 1 ≤ s.cost K i := by
          unfold cost
          rw [record_step]
          omega
        have hz := s.cost_lower K i
        rw [record_step] at hz
        have h1 := Nat.mul_le_mul_right (s.cost K i) (show K+1 ≤ M by omega)
        have h2 := Nat.mul_le_mul_left K hpos
        rw [add_mul, one_mul] at h1
        omega
      · omega
  have hv := (aux N hN le_rfl).1
  rw [Nat.mul_succ]
  omega

theorem one_prime_bound {m N P : ℕ} (hN : m ≤ N) (hP : 1 < P)
    (hp2 : Nat.Coprime 2 P) (hd : ∀ i, m ≤ i → i ≤ N → P ∣ s.v i) :
    s.record N < s.record m + 2 * P * (s.excess 2 N - s.excess 2 m + 1) := by
  let r := Nat.chineseRemainder hp2 1 0
  apply s.periodic_bound (r := r.val) hN (by omega)
  intro i hi hi' u hr hx hy
  obtain ⟨h2,hp⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hp2).mpr hr
  have h2' : ¬ 2 ∣ u := by
    have hu := h2.trans r.property.1
    unfold Nat.ModEq at hu
    omega
  have hpu := Nat.modEq_zero_iff_dvd.mp (hp.trans r.property.2)
  have hn := s.prime_avoided hP (hd (i+1) (by omega) hi')
  apply crossing_two (s.coprime_next i) h2' hx
  exact lt_of_le_of_ne hy (by intro he; rw [← he] at hn; contradiction)

theorem two_prime_bound {m N P Q : ℕ} (hN : m ≤ N) (hP : 1 < P) (hQ : 1 < Q)
    (hp6 : Nat.Coprime 6 P) (hq6 : Nat.Coprime 6 Q) (hpq : Nat.Coprime P Q)
    (hd : ∀ i, m ≤ i → i ≤ N → P ∣ s.v i ∧ Q ∣ s.v i) :
    s.record N < s.record m + 6 * P * Q * (s.excess 4 N - s.excess 4 m + 1) := by
  let r := Nat.chineseRemainder hp6 0 1
  have hco := Nat.coprime_mul_iff_left.mpr ⟨hq6,hpq⟩
  let t := Nat.chineseRemainder hco r.val (Q-1)
  apply s.periodic_bound (r := t.val) hN (by nlinarith)
  intro i hi hi' u hr hx hy
  obtain ⟨hr',hq⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hco).mpr hr
  obtain ⟨h6,hp⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hp6).mpr (hr'.trans t.property.1)
  have h6' := Nat.modEq_zero_iff_dvd.mp (h6.trans r.property.1)
  have hpu := (Nat.modEq_iff_dvd' (show 1 ≤ u by omega)).mp (hp.trans r.property.2).symm
  have hqu : Q ∣ u+1 := by
    have he := (hq.trans t.property.2).add (Nat.ModEq.refl 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Q)] at he
    exact Nat.modEq_zero_iff_dvd.mp (he.trans Nat.modulus_modEq_zero)
  have hn := s.prime_avoided hP (hd i hi (by omega)).1
  have hn' := s.prime_avoided hQ (hd (i+1) (by omega) hi').2
  apply crossing_four (s.coprime_next i) h6' _ hy
  · intro he
    rw [he] at hn'
    contradiction
  · by_contra! hle
    rw [show u-1 = s.p i by omega] at hpu
    contradiction

end Orbit
end Erdos243
