module

public import Erdos243.Tails
public import Erdos243.Crossings

/-!
# An exact reformulation in the input sequence

Here W(n) = (a(0) ··· a(n-1)) / a(n). An upper bound for W(n+1) - W(n)
suffices. No lower bound is assumed. The estimate itself remains open.
-/

@[expose] public section

open Filter

namespace Erdos243

noncomputable def scale (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (denominator a 1 n : ℝ) / a n

def BoundedRises (a : ℕ → ℕ) : Prop :=
  ∃ B : ℝ, ∀ᶠ n in atTop, scale a (n+1) - scale a n ≤ B

variable {a : ℕ → ℕ}

theorem scale_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ scale a n := by
  unfold scale
  positivity

theorem Orbit.scale_identity (s : Orbit a) (hp : ∀ i, 0 < a i)
    {q : ℕ} (hd : s.D = denominator a q) (n : ℕ) :
    (s.C n : ℝ) = q * scale a n + (s.C (n+1) : ℝ) / a n := by
  have he : (s.C (n+1) : ℝ) + s.D n = (a n : ℝ) * s.C n := by
    exact_mod_cast s.stepC n
  have hD : s.D n = q * denominator a 1 n := by simp [hd, denominator]
  rw [hD, Nat.cast_mul] at he
  have hap : (0 : ℝ) < a n := by exact_mod_cast hp n
  unfold scale
  field_simp
  linarith

theorem Orbit.rise_le (s : Orbit a) (h : Hypotheses a)
    {q : ℕ} (hd : s.D = denominator a q) :
    ∀ᶠ n in atTop, (s.C (n+1) : ℝ) - s.C n ≤
      q * (scale a (n+1) - scale a n) := by
  filter_upwards [h.eventually_double, (tendsto_add_atTop_nat 1).eventually (s.small 1)]
    with n ha ht
  change (1:ℤ) * |(s.C (n+1+1) : ℤ) - s.C (n+1)| < s.C (n+1) at ht
  rw [one_mul, abs_lt] at ht
  have h2 : (s.C (n+1+1) : ℝ) ≤ 2 * s.C (n+1) := by
    exact_mod_cast (show s.C (n+1+1) ≤ 2 * s.C (n+1) by omega)
  have he : (s.C (n+1+1) : ℝ) / a (n+1) ≤ (s.C (n+1) : ℝ) / a n := by
    apply (div_le_div_iff₀ (h.pos_real (n+1)) (h.pos_real n)).mpr
    nlinarith [mul_le_mul_of_nonneg_right h2 (h.pos_real n).le,
      mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ s.C (n+1) by positivity)]
  linarith [s.scale_identity h.pos hd n, s.scale_identity h.pos hd (n+1)]

/-- A one-sided sufficient criterion formulated without auxiliary tail variables. -/
theorem sylvester_of_bounded_rises (h : Hypotheses a) (hb : BoundedRises a) :
    Sylvester a := by
  obtain ⟨s,q,_,hd,_⟩ := h.exists_orbit
  obtain ⟨B,hB⟩ := hb
  obtain ⟨H,hH⟩ := exists_nat_gt ((q : ℝ) * B)
  apply s.sylvester_of_bounded_rises h.increasing (H := H)
  filter_upwards [hB, s.rise_le h hd] with n hn hr
  have hq : (0:ℝ) ≤ q := by positivity
  have he := hr.trans ((mul_le_mul_of_nonneg_left hn hq).trans hH.le)
  exact_mod_cast (show (s.C (n+1) : ℝ) ≤ (s.C n : ℝ) + H by linarith)

theorem product_le_of_sylvester (ha : StrictMono a) (hs : Sylvester a) :
    ∃ B : ℕ, ∀ᶠ n in atTop, denominator a 1 n ≤ B * a n := by
  obtain ⟨n₀,h₀⟩ := hs
  obtain ⟨N,hN,hN'⟩ := ((eventually_ge_atTop n₀).and (tendsto_atTop.mp ha.tendsto_atTop 2)).exists
  let B := denominator a 1 N
  have bound (n : ℕ) (hn : N ≤ n) : denominator a 1 n + B ≤ B * a n := by
    induction n, hn using Nat.le_induction with
    | base =>
      change B + B ≤ B * a N
      nlinarith
    | succ k hk ih =>
      rw [denominator_succ]
      nlinarith [Nat.mul_le_mul_left (a k) ih, congrArg (B * ·) (h₀ k (by omega))]
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (Nat.le_add_right _ _).trans (bound n hn)

theorem bounded_rises_of_sylvester (ha : StrictMono a) (hs : Sylvester a) :
    BoundedRises a := by
  obtain ⟨B,hB⟩ := product_le_of_sylvester ha hs
  refine ⟨B, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hB] with n hn
  refine (sub_le_self _ (scale_nonneg a n)).trans ?_
  have hp : (0:ℝ) < a (n+1) := by exact_mod_cast ha (Nat.lt_succ_self n) |>.trans_le' (Nat.zero_le _)
  apply (div_le_iff₀ hp).mpr
  exact_mod_cast (show denominator a 1 (n+1) ≤ B * a (n+1) from hn)

/-- Both directions are proved. The right-hand condition is not known in general. -/
theorem sylvester_iff_bounded_rises (h : Hypotheses a) :
    Sylvester a ↔ BoundedRises a :=
  ⟨bounded_rises_of_sylvester h.increasing, sylvester_of_bounded_rises h⟩

theorem conjecture_iff_bounded_rises :
    Conjecture ↔ ∀ a : ℕ → ℕ, Hypotheses a → BoundedRises a := by
  constructor
  · intro hs a h
    exact (sylvester_iff_bounded_rises h).mp (hs a h)
  · intro hb a h
    exact (sylvester_iff_bounded_rises h).mpr (hb a h)

end Erdos243
