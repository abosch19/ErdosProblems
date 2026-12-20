module

public import Erdos243.Residues

/-!
# Bounded differences of cross-products

For arbitrary integers y(n), put L(n) = y(n) C(n+1) - y(n+1) C(n).
A three-by-three determinant identity implies a dichotomy: either the
recurrence holds or every bounded L is eventually zero. In the latter
case y(n)/C(n) is eventually constant. For y(n+1) = z(n) with z a linear
residue, this constant must be zero.
-/

@[expose] public section

open Filter

namespace Erdos243.Orbit
variable {a : ℕ → ℕ} (s : Orbit a) {z y : ℕ → ℤ}

def bracket (y : ℕ → ℤ) (n : ℕ) : ℤ :=
  y n * s.C (n+1) - y (n+1) * s.C n

theorem bracket_dvd (y : ℕ → ℤ) (n : ℕ) :
    (s.C (n+1) : ℤ) ∣ s.bracket y n * s.jump (n+1) - s.bracket y (n+1) * s.jump n := by
  refine ⟨y n * s.jump (n+1) - y (n+1) * ((s.C (n+2) : ℤ) - s.C n) +
    y (n+2) * s.jump n, ?_⟩
  unfold bracket jump
  ring

theorem bracket_zero (ha : StrictMono a) (hu : ¬ Sylvester a) {B : ℕ}
    (hb : ∀ᶠ n in atTop, |s.bracket y n| ≤ (B : ℤ)) :
    ∀ᶠ n in atTop, s.bracket y n = 0 := by
  by_contra hn
  have he := s.exact_of_bounded_determinants
    (Eventually.of_forall (s.bracket_dvd y)) hb
  exact hu (s.sylvester_of_proportional ha he hb (not_eventually.mp hn))

theorem eventually_proportional (ha : StrictMono a) (hu : ¬ Sylvester a) {B : ℕ}
    (hb : ∀ᶠ n in atTop, |s.bracket y n| ≤ (B : ℤ))
    (hf : ∃ᶠ n in atTop, y n ≠ 0) :
    ∃ (u : ℤ) (v : ℕ), u ≠ 0 ∧ 0 < v ∧
      ∀ᶠ n in atTop, (v : ℤ) * y n = u * s.C n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (s.bracket_zero ha hu hb)
  obtain ⟨i,hi,hyi⟩ := frequently_atTop.mp hf N
  refine ⟨y i, s.C i, hyi, s.posC i, eventually_atTop.mpr ⟨i, fun n hn => ?_⟩⟩
  induction n, hn using Nat.le_induction with
  | base => exact mul_comm _ _
  | succ k hk ih =>
    have he := hN k (by omega)
    unfold bracket at he
    have hp : (s.C k : ℤ) ≠ 0 := by exact_mod_cast (s.posC k).ne'
    apply mul_left_cancel₀ hp
    linear_combination (s.C (k+1) : ℤ) * ih - (s.C i : ℤ) * he

/-- A fixed rational multiple of C(n+1) cannot be a nonzero linear residue
on a non-recurrent orbit. -/
theorem sylvester_of_fixed_fraction (hz : s.LinearResidue z)
    {u : ℤ} {v : ℕ} (hu : u ≠ 0)
    (he : ∀ᶠ n in atTop, (v : ℤ) * z n = u * s.C (n+1)) :
    Sylvester a := by
  by_contra hn
  obtain ⟨n, hd, he0, he1, hs, hj⟩ := (hz.and (he.and
    (((tendsto_add_atTop_nat 1).eventually he).and
    (((tendsto_add_atTop_nat 1).eventually (s.small u.natAbs)).and
     ((tendsto_add_atTop_nat 1).eventually (s.eventually_ne_zero hn)))))).exists
  change (v : ℤ) * z (n+1) = u * s.C (n+1+1) at he1
  change (u.natAbs : ℤ) * |s.jump (n+1)| < s.C (n+1) at hs
  change s.jump (n+1) ≠ 0 at hj
  have div : (s.C (n+1) : ℤ) ∣ u * s.jump (n+1) := by
    obtain ⟨k,hk⟩ := hd
    refine ⟨u * ((a n : ℤ) - 1) - v * k, ?_⟩
    unfold jump
    linear_combination (a n : ℤ) * he0 - he1 - (v : ℤ) * hk
  apply mul_ne_zero hu hj
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div
  rw [← Int.abs_eq_natAbs, ← abs_mul, Int.abs_eq_natAbs] at hs
  omega

/-- A bounded cross-product suffices, even if z is unbounded. -/
theorem sylvester_of_bounded_cross_products (ha : StrictMono a)
    (hz : s.LinearResidue z) (hf : ∃ᶠ n in atTop, z n ≠ 0) {B : ℕ}
    (hb : ∀ᶠ n in atTop,
      |z n * s.C (n+2) - z (n+1) * s.C (n+1)| ≤ (B : ℤ)) : Sylvester a := by
  by_contra hu
  let y (n : ℕ) := z (n-1)
  have hy : ∃ᶠ n in atTop, y n ≠ 0 := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨i,hi,hi'⟩ := frequently_atTop.mp hf N
    exact ⟨i+1, by omega, by simpa [y] using hi'⟩
  have bound : ∀ᶠ n in atTop, |s.bracket y n| ≤ (B : ℤ) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hb
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact hN k (by omega)
  obtain ⟨u,v,hne,_,he⟩ := s.eventually_proportional ha hu bound hy
  apply hu
  exact s.sylvester_of_fixed_fraction hz hne (v := v) ((tendsto_add_atTop_nat 1).eventually he)

end Erdos243.Orbit
