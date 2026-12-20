module

public import Erdos243.OrbitConverse
public import Erdos243.Crossings
public import Mathlib.Data.ZMod.Basic

/-!
# Realizing prescribed finite heights

For arbitrary heights one needs compatible residues modulo suffix products.
With pairwise coprime heights separate columns suffice. For infinite orbits
the initial denominator must be the same at every finite horizon.
-/

@[expose] public section

open Filter

namespace Erdos243

/-- Here w represents D, the negative of Y in the backward equations. -/
def HasColumn (c : ℕ → ℕ) (j : ℕ) : Prop :=
  ∃ w : ℕ → ZMod (c j), w j + c (j+1) = 0 ∧
    ∀ i < j, w i * (w i + c (i+1)) = (c i : ZMod (c j)) * w (i+1)

theorem Orbit.hasColumn {a : ℕ → ℕ} (s : Orbit a) (j : ℕ) : HasColumn s.C j := by
  refine ⟨fun i => (s.D i : ZMod (s.C j)), ?_, ?_⟩
  · rw [← Nat.cast_add, add_comm, s.stepC, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  · intro i _
    dsimp only
    rw [← Nat.cast_add, add_comm (s.D i), s.stepC, s.stepD, Nat.cast_mul, Nat.cast_mul]
    ring

namespace Realization

private def run (c : ℕ → ℕ) (d : ℕ) : ℕ → ℕ
  | 0 => d
  | i+1 => (c (i+1) + run c d i) / c i * run c d i

private theorem run_multiple (c : ℕ → ℕ) (d i : ℕ) : d ∣ run c d i := by
  induction i with
  | zero => exact dvd_rfl
  | succ k ih => exact dvd_mul_of_dvd_right ih _

variable {c : ℕ → ℕ} {N : ℕ}

private theorem choose_start (hpos : ∀ i, 0 < c i)
    (hcop : ∀ i j, i < j → j ≤ N → (c i).Coprime (c j))
    (w : ∀ j, ℕ → ZMod (c j)) (B : ℕ) :
    ∃ d : ℕ, B < d ∧ ∀ j ≤ N, (d : ZMod (c j)) = w j 0 := by
  let t := Finset.range (N+1)
  have hc : (↑t : Set ℕ).Pairwise (Function.onFun Nat.Coprime c) := by
    intro i hi j hj hne
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_or_gt_of_ne hne with hl | hg
    · exact hcop i j hl (by omega)
    · exact (hcop j i hg (by omega)).symm
  let r := Nat.chineseRemainderOfFinset (fun j => (w j 0).val) c t
    (fun i _ => (hpos i).ne') hc
  let M := ∏ i ∈ t, c i
  have hm : 0 < M := Finset.prod_pos fun i _ => hpos i
  refine ⟨r.val + M * (B+1), ?_, ?_⟩
  · have hh : B+1 ≤ M * (B+1) := by
      simpa using Nat.mul_le_mul_right (B+1) (show 1 ≤ M from hm)
    omega
  · intro j hj
    let : NeZero (c j) := ⟨(hpos j).ne'⟩
    have hmj : j ∈ t := Finset.mem_range.mpr (by omega)
    have hzero : (M : ZMod (c j)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      (Finset.dvd_prod_of_mem c hmj)
    have hres := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (r.property j hmj)
    rw [Nat.cast_add, Nat.cast_mul, hzero, zero_mul, add_zero, hres, ZMod.natCast_zmod_val]

/-- Every division in the trajectory is exact, including the flat tail. -/
private theorem exact_run (hpos : ∀ i, 0 < c i)
    (hcop : ∀ i j, i < j → j ≤ N → (c i).Coprime (c j))
    (hflat : ∀ i ≥ N, c i = c N)
    (hcol : ∀ j < N, HasColumn c j) (B : ℕ) :
    ∃ d : ℕ, B < d ∧ ∀ i, c i ∣ c (i+1) + run c d i := by
  classical
  let w (j : ℕ) : ℕ → ZMod (c j) :=
    if hj : j < N then (hcol j hj).choose else fun _ => 0
  have hw (j : ℕ) (hj : j < N) : w j j + c (j+1) = 0 ∧
      ∀ i < j, w j i * (w j i + c (i+1)) = (c i : ZMod (c j)) * w j (i+1) := by
    simp only [w, hj, ↓reduceDIte]
    exact (hcol j hj).choose_spec
  obtain ⟨d,hB,hd⟩ := choose_start hpos hcop w B
  have hdn : c N ∣ d := by
    rw [← ZMod.natCast_eq_zero_iff, hd N le_rfl]
    simp [w]
  have congr (i : ℕ) : ∀ j < N, i ≤ j → (run c d i : ZMod (c j)) = w j i := by
    induction i with
    | zero => exact fun j hj _ => hd j hj.le
    | succ k ih =>
      intro j hj hkj
      have hk : k < N := by omega
      have hdiv : c k ∣ c (k+1) + run c d k := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ih k hk le_rfl, add_comm]
        exact (hw k hk).1
      have he : c k * run c d (k+1) = run c d k * (run c d k + c (k+1)) := by
        rw [run, ← mul_assoc, Nat.mul_div_cancel' hdiv, add_comm, mul_comm]
      apply ((ZMod.isUnit_iff_coprime _ _).mpr (hcop k j hkj hj.le)).mul_left_cancel
      rw [← Nat.cast_mul, he, Nat.cast_mul, Nat.cast_add, ih j hj (by omega)]
      exact (hw j hj).2 k hkj
  refine ⟨d,hB,fun i => ?_⟩
  rcases lt_or_ge i N with hi | hi
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, congr i i hi le_rfl, add_comm]
    exact (hw i hi).1
  · rw [hflat i hi, hflat (i+1) (by omega)]
    exact dvd_add dvd_rfl (hdn.trans (run_multiple c d i))

/-- The suffix product counts every occurrence, even at repeated heights. -/
def suffix (c : ℕ → ℕ) (N i : ℕ) : ℕ := ∏ j ∈ Finset.Icc i N, c j

private theorem suffix_step (c : ℕ → ℕ) {i : ℕ} (hi : i ≤ N) :
    suffix c N i = c i * suffix c N (i+1) := by
  have he : Finset.Icc i N = insert i (Finset.Icc (i+1) N) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold suffix
  rw [he, Finset.prod_insert (by simp)]

/-- A common set of residues, with one factor of the modulus lost at each
division. The first equation is imposed through N, including the boundary. -/
def Compatible (c : ℕ → ℕ) (N : ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ i ≤ N, c i ∣ c (i+1) + w i) ∧
  ∀ i < N, w i * (w i + c (i+1)) ≡ c i * w (i+1) [MOD suffix c N i]

theorem compatible_of_orbit {a : ℕ → ℕ} (s : Orbit a) (n : ℕ) :
    Compatible s.C n s.D := by
  constructor
  · intro i _
    rw [s.stepC]
    exact dvd_mul_left _ _
  · intro i _
    rw [add_comm (s.D i), s.stepC, s.stepD]
    rw [show s.D i * (a i * s.C i) = s.C i * (a i * s.D i) by ring]

private theorem exact_prefix (hpos : ∀ i, 0 < c i) {w : ℕ → ℕ} (hw : Compatible c N w)
    {d : ℕ} (hd : d ≡ w 0 [MOD suffix c N 0]) :
    ∀ i ≤ N, c i ∣ c (i+1) + run c d i := by
  have okay (i : ℕ) (hi : i ≤ N) (he : run c d i ≡ w i [MOD suffix c N i]) :
      c i ∣ c (i+1) + run c d i := by
    have hc : c i ∣ suffix c N i := by rw [suffix_step c hi]; exact dvd_mul_right _ _
    exact ((he.add_left _).dvd_iff hc).mpr (hw.1 i hi)
  have he (i : ℕ) (hi : i ≤ N) : run c d i ≡ w i [MOD suffix c N i] := by
    induction i with
    | zero => exact hd
    | succ k ih =>
      have hk := ih (by omega)
      have hdv := okay k (by omega) hk
      have hh := (hk.mul (hk.add_right (c (k+1)))).trans (hw.2 k hi)
      rw [suffix_step c (show k ≤ N by omega)] at hh
      apply Nat.ModEq.mul_left_cancel' (hpos k).ne'
      rw [run, ← mul_assoc, Nat.mul_div_cancel' hdv,
        add_comm (c (k+1)) (run c d k), mul_comm _ (run c d k)]
      exact hh
  exact fun i hi => okay i hi (he i hi)

/-- Once d is fixed, testing every finite horizon is equivalent to an
infinite integral orbit. The small-jump hypothesis is separate. -/
theorem fixed_start_iff (hpos : ∀ i, 0 < c i)
    (hsmall : ∀ k : ℕ, ∀ᶠ i in atTop, (k : ℤ) * |(c (i+1) : ℤ) - c i| < c i)
    {d : ℕ} (hd : 0 < d) :
    (∀ n, ∃ w, Compatible c n w ∧ d ≡ w 0 [MOD suffix c n 0]) ↔
      ∃ (a : ℕ → ℕ) (s : Orbit a), s.C = c ∧ s.D 0 = d := by
  constructor
  · intro hl
    have hv (i : ℕ) : c i ∣ c (i+1) + run c d i := by
      obtain ⟨w,hw,he⟩ := hl i
      exact exact_prefix hpos hw he i le_rfl
    let a := fun i => (c (i+1) + run c d i) / c i
    have hm (i : ℕ) : c (i+1) + run c d i = a i * c i :=
      (Nat.div_mul_cancel (hv i)).symm
    have hp (i : ℕ) : 0 < run c d i := by
      induction i with
      | zero => exact hd
      | succ i ih =>
        exact Nat.mul_pos (Nat.pos_of_mul_pos_right (by rw [← hm]; omega)) ih
    exact ⟨a,⟨c,run c d,hpos,hp,hm,fun _ => rfl,hsmall⟩,rfl,rfl⟩
  · rintro ⟨a,s,rfl,rfl⟩ n
    exact ⟨s.D,compatible_of_orbit s n,Nat.ModEq.refl _⟩

private theorem from_exact_run (hpos : ∀ i, 0 < c i)
    (hflat : ∀ i ≥ N, c i = c N)
    {d : ℕ} (hB : (∑ i ∈ Finset.range (N+1), c i) < d)
    (hd : ∀ i, c i ∣ c (i+1) + run c d i) :
    ∃ (a : ℕ → ℕ) (s : Orbit a), s.C = c ∧ s.D 0 = d ∧ Hypotheses a ∧
      Sylvester a ∧ ∀ i, tail a i = (c i : ℝ) / s.D i := by
  let M := ∑ i ∈ Finset.range (N+1), c i
  have hcM (i : ℕ) : c i ≤ M := by
    have hh (j : ℕ) (hj : j ≤ N) : c j ≤ M := Finset.single_le_sum
      (f := c) (fun k _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rcases lt_or_ge i N with hi | hi
    · exact hh i hi.le
    · rw [hflat i hi]
      exact hh N le_rfl
  change M < d at hB
  let D := run c d
  let a := fun i => (c (i+1) + D i) / c i
  have hC (i : ℕ) : c (i+1) + D i = a i * c i := (Nat.div_mul_cancel (hd i)).symm
  have hD (i : ℕ) : D (i+1) = a i * D i := rfl
  have hbig (i : ℕ) : M < D i := by
    induction i with
    | zero => change M < d; omega
    | succ i ih =>
      have ha : 0 < a i := Nat.pos_of_mul_pos_right (by rw [← hC]; omega)
      have hm := Nat.mul_le_mul_right (D i) (show 1 ≤ a i from ha)
      rw [hD]
      omega
  have hdp (i : ℕ) : 0 < D i := (Nat.zero_le M).trans_lt (hbig i)
  have hsm (k : ℕ) : ∀ᶠ i in atTop, (k : ℤ) * |(c (i+1) : ℤ) - c i| < c i := by
    filter_upwards [eventually_ge_atTop N] with i hi
    rw [hflat (i+1) (by omega), hflat i hi, sub_self, abs_zero, mul_zero]
    exact_mod_cast hpos N
  let s : Orbit a := ⟨c,D,hpos,hdp,hC,hD,hsm⟩
  have ha : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro i
    apply Nat.lt_of_mul_lt_mul_right (a := c (i+1))
    rw [← hC (i+1), hD]
    have ht := Nat.mul_lt_mul_of_pos_left ((hcM (i+1)).trans_lt (hbig i))
      (s.multiplier_pos i)
    omega
  have hs : Sylvester a := by
    have hz (i : ℕ) (hi : N ≤ i) : s.jump i = 0 := by
      apply (s.jump_zero_iff i).mpr
      exact (hflat (i+1) (by omega)).trans (hflat i hi).symm
    exact ⟨N,fun i hi => s.sylvester_step i (hz i hi) (hz (i+1) (by omega))⟩
  exact ⟨a,s,rfl,rfl,s.hypotheses_of_increasing ha,hs,s.tail_from_orbit⟩

/-- A prescribed large representative works even when heights share factors. -/
theorem realize_repeated (hpos : ∀ i, 0 < c i) (hflat : ∀ i ≥ N, c i = c N)
    {w : ℕ → ℕ} (hw : Compatible c N w)
    {d : ℕ} (hd : d ≡ w 0 [MOD suffix c N 0])
    (hbig : (∑ i ∈ Finset.range (N+1), c i) < d) :
    ∃ (a : ℕ → ℕ) (s : Orbit a), s.C = c ∧ s.D 0 = d ∧ Hypotheses a ∧
      Sylvester a ∧ ∀ i, tail a i = (c i : ℝ) / s.D i := by
  have hv := exact_prefix hpos hw hd
  apply from_exact_run hpos hflat hbig
  intro i
  rcases le_or_gt i N with hi | hi
  · exact hv i hi
  have hN := hv N le_rfl
  rw [hflat (N+1) (by omega), Nat.dvd_add_right dvd_rfl] at hN
  have hp (j : ℕ) (hj : N ≤ j) : c N ∣ run c d j := by
    induction j, hj using Nat.le_induction with
    | base => exact hN
    | succ k _ ih => exact dvd_mul_of_dvd_right ih _
  rw [hflat i hi.le, hflat (i+1) (by omega)]
  exact dvd_add dvd_rfl (hp i hi.le)

/-- Exact finite criterion with no coprimality hypotheses. -/
theorem compatible_iff (hpos : ∀ i, 0 < c i) (hflat : ∀ i ≥ N, c i = c N) :
    (∃ w, Compatible c N w) ↔
      ∀ B : ℕ, ∃ (a : ℕ → ℕ) (s : Orbit a), s.C = c ∧ B < s.D 0 ∧
        Hypotheses a ∧ Sylvester a ∧ ∀ i, tail a i = (c i : ℝ) / s.D i := by
  constructor
  · rintro ⟨w,hw⟩ B
    let t := ∑ i ∈ Finset.range (N+1), c i
    let d := suffix c N 0 * (B+t+1) + w 0
    have hm : 0 < suffix c N 0 := Finset.prod_pos fun i _ => hpos i
    have hb : B+t < d := by
      have h := Nat.mul_le_mul_right (B+t+1) (show 1 ≤ suffix c N 0 from hm)
      unfold d
      omega
    have he : d ≡ w 0 [MOD suffix c N 0] := Nat.ModEq.modulus_mul_add
    obtain ⟨a,s,hc,hd,hs⟩ := realize_repeated hpos hflat hw he (show t < d by omega)
    exact ⟨a,s,hc,by omega,hs⟩
  · intro h
    obtain ⟨a,s,rfl,_⟩ := h 0
    exact ⟨s.D,compatible_of_orbit s _⟩

/-- For pairwise coprime heights up to N, the modular tests are sufficient.
The result gives an actual sequence with the rational sum and growth limit,
and retains the chosen heights as the integral numerators. -/
theorem realize (hpos : ∀ i, 0 < c i)
    (hcop : ∀ i j, i < j → j ≤ N → (c i).Coprime (c j))
    (hflat : ∀ i ≥ N, c i = c N)
    (hcol : ∀ j < N, HasColumn c j) (B : ℕ) :
    ∃ (a : ℕ → ℕ) (s : Orbit a), s.C = c ∧ B < s.D 0 ∧ Hypotheses a ∧
      Sylvester a ∧ ∀ i, tail a i = (c i : ℝ) / s.D i := by
  obtain ⟨d,hB,hd⟩ := exact_run hpos hcop hflat hcol
    (B + ∑ i ∈ Finset.range (N+1), c i)
  obtain ⟨a,s,hc,he,hs⟩ := from_exact_run hpos hflat (by omega) hd
  exact ⟨a,s,hc,by omega,hs⟩

/-- An exact criterion involving only the prescribed heights. -/
theorem columns_iff (hpos : ∀ i, 0 < c i)
    (hcop : ∀ i j, i < j → j ≤ N → (c i).Coprime (c j))
    (hflat : ∀ i ≥ N, c i = c N) :
    (∀ j < N, HasColumn c j) ↔
      ∀ B : ℕ, ∃ (a : ℕ → ℕ) (s : Orbit a), s.C = c ∧ B < s.D 0 ∧
        Hypotheses a ∧ Sylvester a ∧ ∀ i, tail a i = (c i : ℝ) / s.D i := by
  refine ⟨realize hpos hcop hflat, ?_⟩
  intro hh j _
  obtain ⟨a,s,he,_⟩ := hh 0
  rw [← he]
  exact s.hasColumn j

end Realization
end Erdos243
