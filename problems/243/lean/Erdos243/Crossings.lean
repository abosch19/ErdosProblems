module

public import Erdos243.State
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Tactic.Positivity

/-!
# Bounded upward increments

We only bound increases of the unreduced numerator. A drop can be arbitrary.
An upper bound on the rises bounds every common divisor. A maximal common
divisor then forces later multipliers to be pairwise coprime. A Chinese
remainder block prevents the numerator from escaping to infinity.
-/

@[expose] public section

open Filter

namespace Erdos243

/-- An elementary crossing principle for natural-valued sequences. -/
theorem first_crossing {c : ℕ → ℕ} {m z : ℕ}
    (hm : c m ≤ z) (hu : ∃ n ≥ m, z < c n) :
    ∃ n ≥ m, c n ≤ z ∧ z < c (n+1) := by
  let k := Nat.find hu
  obtain ⟨hmk, hk⟩ : m ≤ k ∧ z < c k := Nat.find_spec hu
  have hmk' : m < k := lt_of_le_of_ne hmk (by intro h; rw [h] at hm; omega)
  have low : ¬ (m ≤ k-1 ∧ z < c (k-1)) := Nat.find_min hu (show k-1 < k by omega)
  refine ⟨k-1, by omega, by omega, ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]

namespace Orbit
variable {a : ℕ → ℕ} (s : Orbit a)

theorem denominator_dvd {i j : ℕ} (hij : i ≤ j) : s.D i ∣ s.D j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k _ ih =>
    rw [s.stepD]
    exact dvd_mul_of_dvd_right ih _

theorem common_persists {i j g : ℕ} (hij : i ≤ j) (hc : g ∣ s.C i) (hd : g ∣ s.D i) :
    g ∣ s.C j ∧ g ∣ s.D j := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨hc, hd⟩
  | succ k _ ih =>
    constructor
    · apply (Nat.dvd_add_iff_left ih.2).mpr
      rw [s.stepC]
      exact dvd_mul_of_dvd_right ih.1 _
    · rw [s.stepD]
      exact dvd_mul_of_dvd_right ih.2 _

/-- An upper bound for the rises also bounds every common divisor at every time. -/
theorem common_le {H : ℕ} (hu : ¬ Sylvester a)
    (hb : ∀ᶠ n in atTop, s.C (n+1) ≤ s.C n + H)
    {i g : ℕ} (hc : g ∣ s.C i) (hd : g ∣ s.D i) : g ≤ H := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  let m := max N i
  obtain ⟨j, hj, hj'⟩ := ((eventually_ge_atTop m).and (s.escapes hu (s.C m))).exists
  obtain ⟨k, hk, hk1, hk2⟩ := first_crossing (c := s.C) (m := m) le_rfl ⟨j,hj,hj'⟩
  have d0 := (s.common_persists (show i ≤ k by unfold m at hk; omega) hc hd).1
  have d1 := (s.common_persists (show i ≤ k+1 by unfold m at hk; omega) hc hd).1
  have le := Nat.le_of_dvd (show 0 < s.C (k+1) - s.C k by omega) (Nat.dvd_sub d1 d0)
  have step := hN k (by unfold m at hk; omega)
  omega

/-- Once a largest common divisor is reached, new multipliers share no factors. -/
theorem eventually_coprime {H : ℕ} (hu : ¬ Sylvester a)
    (hb : ∀ᶠ n in atTop, s.C (n+1) ≤ s.C n + H) :
    ∃ N, ∀ i ≥ N, ∀ j > i, (a i).Coprime (a j) := by
  classical
  let P (g : ℕ) := ∃ i, g ∣ s.C i ∧ g ∣ s.D i
  let G := Nat.findGreatest P H
  have h1 : P 1 := ⟨0, one_dvd _, one_dvd _⟩
  have h1H : 1 ≤ H := s.common_le hu hb (i := 0) (one_dvd _) (one_dvd _)
  have hG : P G := Nat.findGreatest_spec h1H h1
  have maximal {g : ℕ} (hp : P g) : g ≤ G := by
    obtain ⟨k, hc, hd⟩ := hp
    by_contra! h
    exact Nat.findGreatest_is_greatest (P := P) h (s.common_le hu hb hc hd) ⟨k,hc,hd⟩
  have hpos : 0 < G := maximal h1
  obtain ⟨N, hC, hD⟩ := hG
  refine ⟨N, fun i hi j hij => ?_⟩
  let d := Nat.gcd (a i) (a j)
  have hdi : d ∣ a i := Nat.gcd_dvd_left _ _
  have hdj : d ∣ a j := Nat.gcd_dvd_right _ _
  have hdD : d * G ∣ s.D j := by
    apply dvd_trans _ (s.denominator_dvd (Nat.succ_le_of_lt hij))
    rw [s.stepD]
    exact Nat.mul_dvd_mul hdi (s.common_persists hi hC hD).2
  have hdC : d * G ∣ s.C (j+1) := by
    apply (Nat.dvd_add_iff_left hdD).mpr
    rw [s.stepC]
    exact Nat.mul_dvd_mul hdj (s.common_persists (by omega : N ≤ j) hC hD).1
  have hm : d * G ≤ G :=
    maximal ⟨j+1, hdC, dvd_trans hdD (s.denominator_dvd (Nat.le_succ j))⟩
  have hd1 : d ≤ 1 := le_of_mul_le_mul_right (by simpa using hm : d * G ≤ 1 * G) hpos
  have hd0 : 0 < d := by
    have hc := s.posC (i+1)
    have hs := s.stepC i
    have ha : a i ≠ 0 := by intro h; rw [h, zero_mul] at hs; omega
    exact Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha)
  exact Nat.coprime_iff_gcd_eq_one.mpr (show d = 1 by omega)


/-- Bounded upward increments of the numerator force the Sylvester recurrence. -/
theorem sylvester_of_bounded_rises (ha : StrictMono a) {H : ℕ}
    (hb : ∀ᶠ n in atTop, s.C (n+1) ≤ s.C n + H) : Sylvester a := by
  by_contra hu
  obtain ⟨N, hN⟩ := s.eventually_coprime hu hb
  obtain ⟨R, hR⟩ := eventually_atTop.mp hb
  obtain ⟨L, hL⟩ := eventually_atTop.mp (tendsto_atTop.mp ha.tendsto_atTop (H+1))
  let t := N + R + L
  let f (i : ℕ) := a (t+i)
  have hf (i : ℕ) : H < f i := hL (t+i) (by unfold t; omega)
  have cop (i j : ℕ) (hne : i ≠ j) : (f i).Coprime (f j) := by
    rcases lt_or_gt_of_ne hne with hl | hg
    · exact hN (t+i) (by unfold t; omega) (t+j) (by omega)
    · exact (hN (t+j) (by unfold t; omega) (t+i) (by omega)).symm
  let r := Nat.chineseRemainderOfFinset (fun i => i) f (Finset.range H)
    (fun i _ => (Nat.zero_le H).trans_lt (hf i) |>.ne')
    (fun i _ j _ hne => cop i j hne)
  let m := t+H
  have divD (i : ℕ) (hi : i < H) : f i ∣ s.D m := by
    apply dvd_trans _ (s.denominator_dvd (show t+i+1 ≤ m by unfold m; omega))
    rw [s.stepD]
    exact dvd_mul_right _ _
  let z := r.val + s.D m * s.C m
  have hz : s.C m ≤ z := by
    have le := Nat.mul_le_mul_right (s.C m) (show 1 ≤ s.D m from s.posD m)
    unfold z
    omega
  obtain ⟨j, hj, hj'⟩ := ((eventually_ge_atTop m).and (s.escapes hu z)).exists
  obtain ⟨n, hn, hn1, hn2⟩ := first_crossing hz ⟨j,hj,hj'⟩
  have step := hR n (by unfold m t at hn; omega)
  let i := z - s.C n
  have hi : i < H := by unfold i; omega
  have hrem : z ≡ i [MOD f i] := by
    have hmul := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (divD i hi) (s.C m))
    have hr := r.property i (Finset.mem_range.mpr hi)
    simpa only [add_zero] using hr.add hmul
  have hdc : f i ∣ s.C n := by
    have he := (Nat.modEq_iff_dvd' (show i ≤ z by unfold i; omega)).mp hrem.symm
    rwa [show z-i = s.C n by unfold i; omega] at he
  have bound := s.common_le hu hb hdc (dvd_trans (divD i hi) (s.denominator_dvd hn))
  exact (hf i).not_ge bound

end Orbit
end Erdos243
