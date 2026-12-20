module

public import Erdos243.Egyptian
public import Erdos243.Realization

/-!
# Reduction to a prescribed positive rational reciprocal sum

A finite set of new terms can be merged into a sufficiently sparse tail.
All sufficiently late terms, and hence the Sylvester question, stay unchanged
up to a shift. In particular any one positive rational sum suffices.
-/

@[expose] public section

noncomputable section
open Filter Topology

namespace Erdos243.Normalization

variable {a b : ℕ → ℕ}

/-- The two sequences agree after dropping finite prefixes of possibly
different lengths. -/
def SameTail (a b : ℕ → ℕ) : Prop :=
  ∃ k l : ℕ, ∀ i, b (i+k) = a (i+l)

theorem SameTail.sylvester (h : SameTail a b) (hb : Sylvester b) : Sylvester a := by
  obtain ⟨k,l,he⟩ := h
  obtain ⟨n,hn⟩ := hb
  refine ⟨n+l,fun i hi => ?_⟩
  have ht := hn (i-l+k) (by omega)
  rw [show i-l+k+1=i-l+1+k by omega, he, he, show i-l+1+l=i+1 by omega,
    show i-l+l=i by omega] at ht
  exact ht

theorem SameTail.ratio (h : SameTail a b) (ha : Hypotheses a) :
    Tendsto (fun n => (b (n+1) : ℝ) / (b n : ℝ)^2) atTop (𝓝 1) := by
  obtain ⟨k,l,he⟩ := h
  apply (tendsto_add_atTop_iff_nat k).mp
  apply ((tendsto_add_atTop_iff_nat l).mpr ha.ratio).congr'
  refine Eventually.of_forall fun i => ?_
  dsimp
  rw [show i+k+1 = i+1+k by omega, he, he, show i+l+1 = i+1+l by omega]

private theorem prepend_finset {t : ℚ} (ha : StrictMono a)
    (ht : HasSum (fun i => (a i : ℚ)⁻¹) t)
    (s : Finset ℕ) (L : ℕ) (hL : L < a 0) (hs : ∀ x ∈ s, L < x ∧ x < a 0) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ L < b 0 ∧ (∀ i, b (i+s.card) = a i) ∧
      HasSum (fun i => (b i : ℚ)⁻¹) ((∑ x ∈ s, (x : ℚ)⁻¹)+t) := by
  induction s using Finset.induction_on_min generalizing L with
  | empty => exact ⟨a,ha,hL,by simp,by simpa using ht⟩
  | insert j s hmin ih =>
    have hj := hs j (Finset.mem_insert_self _ _)
    have hjs : j ∉ s := fun hh => (hmin j hh).false
    obtain ⟨c,hc,hj0,he,hct⟩ := ih j hj.2 fun x hx =>
      ⟨hmin x hx,(hs x (Finset.mem_insert_of_mem hx)).2⟩
    let b : ℕ → ℕ
      | 0 => j
      | i+1 => c i
    refine ⟨b,strictMono_nat_of_lt_succ ?_,hj.1,?_,?_⟩
    · intro i
      cases i with
      | zero => exact hj0
      | succ i => exact hc (Nat.lt_succ_self _)
    · intro i
      rw [Finset.card_insert_of_notMem hjs, ← add_assoc]
      exact he i
    · rw [Finset.sum_insert hjs]
      apply (hasSum_nat_add_iff' 1).mp
      rw [Finset.sum_range_one, show b 0 = j from rfl, add_assoc, add_sub_cancel_left]
      exact hct

private theorem merge_finset {t : ℚ} (ha : StrictMono a)
    (ht : HasSum (fun i => (a i : ℚ)⁻¹) t)
    (s : Finset ℕ) (L : ℕ) (hL : L < a 0)
    (hs : ∀ x ∈ s, L < x ∧ x ∉ Set.range a) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ L < b 0 ∧ SameTail a b ∧
      HasSum (fun i => (b i : ℚ)⁻¹) ((∑ x ∈ s, (x : ℚ)⁻¹)+t) := by
  obtain ⟨k,hk⟩ := (ha.tendsto_atTop.eventually
    (eventually_gt_atTop (∑ x ∈ s, x))).exists
  let S := s ∪ (Finset.range k).image a
  have hdis : Disjoint s ((Finset.range k).image a) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hy
    exact (hs x hx).2 ⟨i,he⟩
  have hS (x : ℕ) (hx : x ∈ S) : L < x ∧ x < a k := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ⟨(hs x hx).1,lt_of_le_of_lt (Finset.single_le_sum (f := id)
        (fun i _ => Nat.zero_le _) hx) hk⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨hL.trans_le (ha.monotone (Nat.zero_le _)), ha (Finset.mem_range.mp hi)⟩
  have ham : StrictMono (fun i => a (i+k)) := fun _ _ h => ha (Nat.add_lt_add_right h _)
  have hl : L < a (0+k) := hL.trans_le (ha.monotone (Nat.zero_le _))
  obtain ⟨b,hb,hb0,he,hbt⟩ := prepend_finset ham ((hasSum_nat_add_iff' k).mpr ht) S L
    hl (by simpa using hS)
  refine ⟨b,hb,hb0,⟨S.card,k,he⟩,?_⟩
  unfold S at hbt
  rw [Finset.sum_union hdis,Finset.sum_image ha.injective.injOn] at hbt
  convert hbt using 1
  abel

private theorem sparse_eventually (ha : Hypotheses a) :
    ∀ᶠ i in atTop, 6 * a i < a (i+1) := by
  filter_upwards [ha.ratio.eventually_const_le (show (1 : ℝ)/2 < 1 by norm_num),
    tendsto_atTop.mp ha.tends_to_infinity 13] with i hi h13
  have he := (le_div_iff₀ (pow_pos (ha.pos_real i) 2)).mp hi
  have ht : (6 : ℝ) * a i < a (i+1) := by nlinarith
  exact_mod_cast ht

/-- All positive rational target sums can be realized without changing
the given sequence beyond a finite prefix, up to reindexing. -/
theorem prescribe (ha : Hypotheses a) {r : ℚ} (hr : 0 < r) (L : ℕ) :
    ∃ b : ℕ → ℕ, Hypotheses b ∧ L < b 0 ∧ SameTail a b ∧
      HasSum (fun i => (b i : ℝ)⁻¹) (r : ℝ) := by
  obtain ⟨B,q,hB,hq,hfill⟩ := fill_below r hr L
  have hlim : Tendsto (tail a) atTop (𝓝 0) := tendsto_sum_nat_add (fun i => (a i : ℝ)⁻¹)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨n,hs⟩ := (eventually_atTop.mp
    ((sparse_eventually ha).and ((ha.increasing.tendsto_atTop.eventually
      (eventually_ge_atTop B)).and (hlim.eventually_lt_const hqr))))
  let c := fun i => a (i+n)
  have hc : StrictMono c := fun _ _ h => ha.increasing (Nat.add_lt_add_right h _)
  have hcB (i : ℕ) : B ≤ c i := (hs (i+n) (by omega)).2.1
  have hsp : Sparse c := by
    intro i
    unfold c
    rw [show i+1+n=i+n+1 by omega]
    exact (hs (i+n) (by omega)).1
  obtain ⟨t,ht⟩ : ∃ t : ℚ, HasSum (fun i => (c i : ℚ)⁻¹) t := by
    obtain ⟨t,ht⟩ := (summable_nat_add_iff n).mpr ha.summable_rat
    exact ⟨t,by simpa only [one_div] using ht⟩
  have he : tail a n = (t : ℝ) :=
    ((hasSum_rat_iff c t).mp (by simpa only [one_div] using ht)).tsum_eq
  have htp : 0 ≤ t := by
    have hh := (ha.tail_pos n).le
    rw [he] at hh
    exact_mod_cast hh
  have htq : t < q := by
    have hh := (hs n le_rfl).2.2
    rw [he] at hh
    exact_mod_cast hh
  obtain ⟨s,hmem,hsum⟩ := hfill c hsp hcB t htp htq
  obtain ⟨b,hb,hb0,⟨k,l,heq⟩,hbt⟩ := merge_finset hc ht s L (hB.trans_le (hcB 0)) hmem
  rw [hsum] at hbt
  have heq' : SameTail a b := ⟨k,l+n,fun i => by rw [heq]; unfold c; rw [add_assoc]⟩
  have ht' := (hasSum_rat_iff b r).mp (by simpa only [one_div] using hbt)
  refine ⟨b,⟨?_,hb,heq'.ratio ha,r,ht'.tsum_eq⟩,hb0,heq',ht'⟩
  intro i
  exact (Nat.zero_le L).trans_lt (hb0.trans_le (hb.monotone (Nat.zero_le _)))

/-- It is enough to prove the conjecture for any one positive rational
total sum. The first denominator may also be required to exceed L. -/
theorem prescribed_iff {r : ℚ} (hr : 0 < r) (L : ℕ) :
    Conjecture ↔ ∀ b : ℕ → ℕ, Hypotheses b → L < b 0 →
      HasSum (fun i => (b i : ℝ)⁻¹) (r : ℝ) → Sylvester b := by
  constructor
  · exact fun H b hb _ _ => H b hb
  · intro H a ha
    obtain ⟨b,hb,hL,hst,ht⟩ := prescribe ha hr L
    exact hst.sylvester (H b hb hL ht)

/-- The normalized question needs no rationality or summability assumption
other than the assertion that the reciprocal series has sum one. -/
theorem sum_one_iff :
    Conjecture ↔ ∀ b : ℕ → ℕ, (∀ i, 0 < b i) → StrictMono b →
      Tendsto (fun n => (b (n+1) : ℝ) / (b n : ℝ)^2) atTop (𝓝 1) →
      HasSum (fun i => (b i : ℝ)⁻¹) 1 → Sylvester b := by
  constructor
  · exact fun H b hp hm ht hs => H b ⟨hp,hm,ht,1,by simpa using hs.tsum_eq⟩
  · intro H
    apply (prescribed_iff (show (0 : ℚ) < 1 by norm_num) 0).mpr
    intro b hb _ hs
    exact H b hb.pos hb.increasing hb.ratio (by simpa using hs)

/-- Any admissible ordered finite prefix may be specified as well, even
if it contains many small denominators. -/
theorem prescribe_prefix (ha : Hypotheses a) (p : ℕ → ℕ) (k : ℕ)
    (hp : ∀ i < k, 0 < p i) (hm : ∀ i j, i < j → j < k → p i < p j)
    {r : ℚ} (hr : (∑ i ∈ Finset.range k, (p i : ℚ)⁻¹) < r) :
    ∃ b : ℕ → ℕ, Hypotheses b ∧ (∀ i < k, b i = p i) ∧ SameTail a b ∧
      HasSum (fun i => (b i : ℝ)⁻¹) (r : ℝ) := by
  let L := ∑ i ∈ Finset.range k, p i
  have hpL (i : ℕ) (hi : i < k) : p i ≤ L := Finset.single_le_sum (f := p)
    (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  obtain ⟨c,hc,hcL,⟨u,v,he⟩,ht⟩ := prescribe ha (sub_pos.mpr hr) L
  let b := fun i => if i < k then p i else c (i-k)
  have he1 (i : ℕ) (hi : i < k) : b i = p i := ite_eq_left hi
  have he2 (i : ℕ) : b (i+k) = c i := by simp [b]
  have hb : StrictMono b := by
    intro i j hij
    rcases lt_or_ge j k with hj | hj
    · rw [he1 j hj, he1 i (by omega)]
      exact hm i j hij hj
    · unfold b
      rw [ite_eq_right (by omega : ¬ j < k)]
      split
      · next hi => exact (hpL i hi).trans_lt (hcL.trans_le (hc.increasing.monotone (Nat.zero_le _)))
      · exact hc.increasing (by omega)
  have hpos (i : ℕ) : 0 < b i := by
    unfold b
    split
    · next hi => exact hp i hi
    · exact hc.pos _
  have hs : SameTail a b := ⟨u+k,v,fun i => by rw [← add_assoc, he2, he]⟩
  have hsum : HasSum (fun i => (b i : ℝ)⁻¹) (r : ℝ) := by
    apply (hasSum_nat_add_iff' k).mp
    have hh : (∑ i ∈ Finset.range k, (b i : ℝ)⁻¹) =
        ∑ i ∈ Finset.range k, (p i : ℝ)⁻¹ := by
      exact Finset.sum_congr rfl fun i hi => by rw [he1 i (Finset.mem_range.mp hi)]
    rw [hh]
    simpa only [he2, Rat.cast_sub, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using ht
  exact ⟨b,⟨hpos,hb,hs.ratio ha,r,hsum.tsum_eq⟩,he1,hs,hsum⟩

theorem prefix_iff (p : ℕ → ℕ) (k : ℕ)
    (hp : ∀ i < k, 0 < p i) (hm : ∀ i j, i < j → j < k → p i < p j)
    {r : ℚ} (hr : (∑ i ∈ Finset.range k, (p i : ℚ)⁻¹) < r) :
    Conjecture ↔ ∀ b : ℕ → ℕ, Hypotheses b → (∀ i < k, b i = p i) →
      HasSum (fun i => (b i : ℝ)⁻¹) (r : ℝ) → Sylvester b := by
  constructor
  · exact fun H b hb _ _ => H b hb
  · intro H a ha
    obtain ⟨b,hb,hp',hst,ht⟩ := prescribe_prefix ha p k hp hm hr
    exact hst.sylvester (H b hb hp' ht)

/-- Late Sylvester steps force the integral heights themselves to settle,
even for an unreduced orbit with a nonmonotone finite prefix. -/
theorem flat_iff (s : Orbit a) : Sylvester a ↔ ∀ᶠ i in atTop, s.C (i+1) = s.C i := by
  constructor
  · rintro ⟨N,hN⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    apply (s.jump_zero_iff n).mp
    by_contra hne
    have grow (i : ℕ) (hi : n ≤ i) : s.D i ≤ s.D n * (s.jump i).natAbs := by
      induction i, hi using Nat.le_induction with
      | base =>
        have ht : 1 ≤ (s.jump n).natAbs := Int.natAbs_pos.mpr hne
        simpa using Nat.mul_le_mul_left (s.D n) ht
      | succ i hi ih =>
        have ht : (a i : ℤ)^2 - a i + 1 - a (i+1) = 0 := by
          have he : (a (i+1) : ℤ)+a i = (a i : ℤ)^2 + 1 := by exact_mod_cast hN i (by omega)
          linarith
        rw [s.stepD, s.jump_identity, ht, zero_mul, sub_zero, Int.natAbs_mul,
          Int.natAbs_pow, Int.natAbs_natCast]
        calc
          _ ≤ a i * (s.D n * (s.jump i).natAbs) := Nat.mul_le_mul_left _ ih
          _ = s.D n * (a i * (s.jump i).natAbs) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
            (Nat.le_self_pow (show (2 : ℕ) ≠ 0 by decide) _))
    obtain ⟨i,hi,hs,hh⟩ := ((eventually_ge_atTop n).and ((s.small 1).and
      (s.inverseTail_limit.eventually (eventually_gt_atTop (s.D n : ℝ))))).exists
    have hc : (0 : ℝ) < s.C i := by exact_mod_cast s.posC i
    have hm : s.D n * s.C i < s.D i := by
      exact_mod_cast (lt_div_iff₀ hc).mp hh
    have hj : (s.jump i).natAbs ≤ s.C i := by
      change ((1 : ℕ) : ℤ) * |s.jump i| < s.C i at hs
      rw [Int.abs_eq_natAbs] at hs
      omega
    exact hm.not_ge ((grow i hi).trans (Nat.mul_le_mul_left _ hj))
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    exact ⟨N,fun i hi => s.sylvester_step i ((s.jump_zero_iff i).mpr (hN i hi))
      ((s.jump_zero_iff (i+1)).mpr (hN _ (by omega)))⟩

open Realization in
/-- A statement entirely about positive integers, with both initial
coordinates fixed to one. The witness residues can vary with n. -/
theorem unit_residues_iff :
    Conjecture ↔ ∀ c : ℕ → ℕ, c 0 = 1 → (∀ i, 0 < c i) →
      (∀ k : ℕ, ∀ᶠ i in atTop, (k : ℤ) * |(c (i+1) : ℤ) - c i| < c i) →
      (∀ n, ∃ w, Compatible c n w ∧ 1 ≡ w 0 [MOD suffix c n 0]) →
      ∀ᶠ i in atTop, c (i+1) = c i := by
  constructor
  · intro H c _ hp hs hw
    obtain ⟨a,s,rfl,_⟩ := (fixed_start_iff hp hs (show (0 : ℕ) < 1 by decide)).mp hw
    exact (flat_iff s).mp (conjecture_iff_orbits.mp H a s)
  · intro H
    apply sum_one_iff.mpr
    intro b hp hm ht hsum
    have he : (∑' i, (b i : ℝ)⁻¹) = ((1 : ℚ) : ℝ) := by simpa using hsum.tsum_eq
    have hb : Hypotheses b := ⟨hp,hm,ht,1,he⟩
    obtain ⟨s,hd,hc⟩ := hb.orbit_for 1 he
    have hd0 : s.D 0 = 1 := by simp [hd, denominator]
    have hc0 : s.C 0 = 1 := by
      have hh := hc 0
      simp only [hd0, tail, add_zero, he, Rat.cast_one, Nat.cast_one, one_mul] at hh
      exact_mod_cast hh
    apply (flat_iff s).mpr
    apply H s.C hc0 s.posC s.small
    exact (fixed_start_iff s.posC s.small (show (0 : ℕ) < 1 by decide)).mpr ⟨b,s,rfl,hd0⟩

end Erdos243.Normalization

end
