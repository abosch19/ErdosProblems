module

public import Erdos243.Catalogue
public import Mathlib.Analysis.PSeries

/-!
# Finite Egyptian sums avoiding a sparse set of denominators

Once the forbidden values grow by a factor greater than six, a collision
in the greedy expansion is resolved within a disjoint interval [d,6d].
This will allow finite changes of any tail in Erdős problem 243.
-/

@[expose] public section

noncomputable section
open Filter Topology

namespace Erdos243.Normalization

variable {a : ℕ → ℕ}

/-- A gap condition only on the forbidden denominators. -/
def Sparse (a : ℕ → ℕ) : Prop := ∀ i, 6 * a i < a (i+1)

theorem Sparse.gap (h : Sparse a) (i j : ℕ) (hij : i < j) : 6 * a i < a j := by
  have hm := strictMono_nat_of_lt_succ (f := a) (fun n => by have := h n; omega)
  exact (h i).trans_le (hm.monotone hij)

private theorem unit_block (h : Sparse a) (d : ℕ) (hd : 0 < d) :
    ∃ s : Finset ℕ, (∀ x ∈ s, d ≤ x ∧ x ≤ 6*d ∧ x ∉ Set.range a) ∧
      (∑ x ∈ s, (x : ℚ)⁻¹) = (d : ℚ)⁻¹ := by
  by_cases hm : d ∈ Set.range a
  · obtain ⟨i,rfl⟩ := hm
    have hex (x : ℕ) (hx : a i < x) (hb : x ≤ 6*a i) : x ∉ Set.range a := by
      rintro ⟨j,rfl⟩
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (h.gap i j hij).not_ge hb
      · subst j; omega
      · have := h.gap j i hij
        omega
    refine ⟨{2*a i,3*a i,6*a i}, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact ⟨by omega,by omega,hex x (by omega) (by omega)⟩
    · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
      have hp : (0 : ℚ) < a i := by exact_mod_cast hd
      push_cast
      field_simp
      ring
  · exact ⟨{d},by simpa using And.intro (show d ≤ 6*d by omega) hm,by simp⟩

/-- Greedy expansion above B, avoiding all values of a. -/
theorem avoiding_greedy (h : Sparse a) (u v B : ℕ) (hv : 0 < v) (hb : 8 ≤ B)
    (huv : B*u ≤ v) :
    ∃ s : Finset ℕ, (∀ x ∈ s, B ≤ x ∧ x ∉ Set.range a) ∧
      (∑ x ∈ s, (x : ℚ)⁻¹) = (u : ℚ)/v := by
  induction u using Nat.strong_induction_on generalizing v B with
  | ind u ih =>
    by_cases hz : u = 0
    · exact ⟨∅,by simp,by simp [hz]⟩
    have hu : 0 < u := Nat.pos_of_ne_zero hz
    let d := (v-1)/u+1
    have hdu : v ≤ d*u := by
      have hh := (Nat.div_lt_iff_lt_mul hu).mp (show (v-1)/u < d from Nat.lt_succ_self _)
      omega
    have hbd : B ≤ d := by
      by_contra! hlt
      have hl := Nat.mul_lt_mul_of_pos_right hlt hu
      omega
    have hd : 0 < d := by omega
    let t := d*u-v
    have ht : t < u := by
      have ha := Nat.div_mul_le_self (v-1) u
      unfold t d
      rw [Nat.add_mul, one_mul]
      omega
    have hgap : 7*d*t ≤ v*d := by
      have ha := Nat.mul_le_mul_right u hb
      rw [show 7*d*t=7*t*d by ring]
      exact Nat.mul_le_mul_right d (by omega)
    obtain ⟨r,hr,her⟩ := ih t ht (v*d) (7*d) (by positivity) (by omega) hgap
    obtain ⟨s,hs,hes⟩ := unit_block h d hd
    have hdis : Disjoint s r := Finset.disjoint_left.mpr fun x hx hy => by
      have := (hs x hx).2.1
      have := (hr x hy).1
      omega
    refine ⟨s ∪ r, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ⟨hbd.trans (hs x hx).1,(hs x hx).2.2⟩
      · have := (hr x hx).1
        exact ⟨by omega,(hr x hx).2⟩
    · rw [Finset.sum_union hdis, hes, her, Nat.cast_mul]
      have htt : (t : ℚ) = d*u-(v : ℚ) := by
        unfold t
        rw [Nat.cast_sub hdu, Nat.cast_mul]
      rw [htt]
      field_simp
      ring

theorem avoiding_fraction (h : Sparse a) {r : ℚ} (hr : 0 ≤ r) {B : ℕ}
    (hb : 8 ≤ B) (hbr : r ≤ (B : ℚ)⁻¹) :
    ∃ s : Finset ℕ, (∀ x ∈ s, B ≤ x ∧ x ∉ Set.range a) ∧ (∑ x ∈ s, (x : ℚ)⁻¹) = r := by
  let u := r.num.toNat
  have he : (u : ℚ) / r.den = r := by
    have hu : (u : ℚ) = r.num := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)]
    rw [hu]
    exact Rat.num_div_den r
  have hp : (0 : ℚ) < B := by exact_mod_cast (show 0 < B by omega)
  have hd : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have ht : (u : ℚ) / r.den ≤ 1 / B := by rw [he, one_div]; exact hbr
  have hm := (div_le_div_iff₀ hd hp).mp ht
  rw [one_mul, mul_comm] at hm
  obtain ⟨s,hs,hh⟩ := avoiding_greedy h u r.den B r.den_pos hb (by exact_mod_cast hm)
  exact ⟨s,hs,hh.trans he⟩

/-- Subtract consecutive reciprocals until the nonzero remainder is small
enough for the greedy construction. The endpoints depend on r and L only. -/
theorem harmonic_prefix (r : ℚ) (hr : 0 < r) (L : ℕ) (hl : 8 ≤ L) :
    ∃ (B : ℕ) (q : ℚ), L ≤ B ∧ 0 < q ∧ q ≤ (B : ℚ)⁻¹ ∧
      (∑ x ∈ Finset.Ico L B, (x : ℚ)⁻¹) + q = r := by
  classical
  have hdiv : ¬Summable (fun i : ℕ => ((i+L : ℕ) : ℝ)⁻¹) :=
    fun h => Real.not_summable_natCast_inv ((summable_nat_add_iff L).mp h)
  let f (n : ℕ) := ∑ i ∈ Finset.range n, ((i+L : ℕ) : ℚ)⁻¹
  have hex : ∃ n, r ≤ f n := by
    by_contra! hh
    apply hdiv
    apply summable_of_sum_range_le (fun _ => by positivity) (c := (r : ℝ))
    intro n
    have he : (f n : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hh n).le
    simpa only [f, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using he
  let k := Nat.find hex
  have hk : r ≤ f k := Nat.find_spec hex
  have hkn : k ≠ 0 := by
    intro hz
    rw [hz] at hk
    simp [f] at hk
    exact hr.not_ge hk
  let n := k-1
  have he : k = n+1 := by unfold n; omega
  have hn : f n < r := not_le.mp (Nat.find_min hex (show n < k by omega))
  let B := n+L
  have hstep : f k = f n + (B : ℚ)⁻¹ := by rw [he]; exact Finset.sum_range_succ _ _
  refine ⟨B,r-f n,by unfold B; omega,sub_pos.mpr hn,by linarith,?_⟩
  have hs : (∑ x ∈ Finset.Ico L B, (x : ℚ)⁻¹) = f n := by
    unfold B f
    rw [add_comm n L, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  rw [hs]
  ring

/-- The gap below the target may be any small rational, supplied by a
sparse tail. The cutoff and tolerance are chosen independently of that tail. -/
theorem fill_below (r : ℚ) (hr : 0 < r) (L : ℕ) :
    ∃ (B : ℕ) (q : ℚ), L < B ∧ 0 < q ∧
      ∀ a : ℕ → ℕ, Sparse a → (∀ i, B ≤ a i) → ∀ t : ℚ, 0 ≤ t → t < q →
        ∃ s : Finset ℕ, (∀ x ∈ s, L < x ∧ x ∉ Set.range a) ∧
          (∑ x ∈ s, (x : ℚ)⁻¹) + t = r := by
  let R := L+8
  obtain ⟨B,q,hb,hq,hqb,he⟩ := harmonic_prefix r hr R (by unfold R; omega)
  refine ⟨B,q,by unfold R at *; omega,hq,?_⟩
  intro a ha hB t ht htq
  obtain ⟨s,hs,hh⟩ := avoiding_fraction ha (sub_nonneg.mpr htq.le)
    (show 8 ≤ B by unfold R at *; omega) (by linarith)
  have hl : L < R := by unfold R; omega
  have hd : Disjoint (Finset.Ico R B) s := Finset.disjoint_left.mpr fun x hx hx' =>
    (Finset.mem_Ico.mp hx).2.not_ge (hs x hx').1
  refine ⟨Finset.Ico R B ∪ s,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hx
      refine ⟨by omega,?_⟩
      rintro ⟨i,rfl⟩
      exact h2.not_ge (hB i)
    · exact ⟨hl.trans_le (hb.trans (hs x hx).1),(hs x hx).2⟩
  · rw [Finset.sum_union hd,hh]
    linarith

end Erdos243.Normalization

end
