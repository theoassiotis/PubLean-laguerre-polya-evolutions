import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! The truncated-power formula (55) and its derivative recurrence (59)
in arXiv:2408.00717v2. The finite set of distinct knots lets the deletion
of either endpoint be expressed without reindexing the other knots. -/

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace ISDE.Approximation

/-- A truncated power, with the zeroth power interpreted as the indicator
of the open positive half-line. Its value at a knot is immaterial to
the spline density. -/
noncomputable def truncatedPower (a : ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  if y < a then (a - y) ^ j else 0

theorem hasDerivAt_truncatedPower_succ (a y : ℝ) (j : ℕ) (h : y ≠ a) :
    HasDerivAt (truncatedPower a (j+1)) (-(j+1 : ℝ) * truncatedPower a j y) y := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have he : truncatedPower a (j+1) =ᶠ[𝓝 y] fun x => (a - x) ^ (j+1) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact ite_eq_left hx
    have hk := ((hasDerivAt_const y a).sub (hasDerivAt_id y)).pow (j+1)
    rw [truncatedPower, ite_eq_left hlt]
    convert hk.congr_of_eventuallyEq he using 1
    simp only [Pi.sub_apply, id_eq]
    push_cast
    ring
  · have he : truncatedPower a (j+1) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact ite_eq_right hx.not_gt
    simpa only [truncatedPower, ite_eq_right hgt.not_gt, mul_zero] using
      (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq he

theorem contDiffAt_truncatedPower (a y : ℝ) (j : ℕ) (h : y ≠ a) :
    ContDiffAt ℝ ∞ (truncatedPower a j) y := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · refine (((contDiff_const (c := a)).sub contDiff_id).pow j).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    exact ite_eq_left hx
  · refine (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    exact ite_eq_right hx.not_gt

variable {ι : Type*} [DecidableEq ι]

/-- The nodal product in (55). -/
noncomputable def splineDenominator (s : Finset ι) (b : ι → ℝ) (i : ι) : ℝ :=
  ∏ j ∈ s.erase i, (b i - b j)

/-- The explicit B-spline density formula for a finite set of distinct
knots. The derivative recurrence is stated away from the knots. -/
noncomputable def explicitSpline (s : Finset ι) (b : ι → ℝ) (y : ℝ) : ℝ :=
  (s.card - 1 : ℕ) *
    ∑ i ∈ s, truncatedPower (b i) (s.card - 2) y / splineDenominator s b i

theorem explicitSpline_map {κ : Type*} [DecidableEq κ] (e : ι ↪ κ)
    (s : Finset ι) (b : κ → ℝ) :
    explicitSpline (s.map e) b = explicitSpline s (b ∘ e) := by
  funext y
  simp only [explicitSpline, Finset.card_map, Finset.sum_map, Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [splineDenominator, splineDenominator, ← Finset.map_erase, Finset.prod_map]
  rfl

theorem contDiffAt_explicitSpline (s : Finset ι) (b : ι → ℝ) {y : ℝ}
    (hy : ∀ i ∈ s, y ≠ b i) : ContDiffAt ℝ ∞ (explicitSpline s b) y := by
  unfold explicitSpline
  have h (i : ι) (hi : i ∈ s) :
      ContDiffAt ℝ ∞ (fun z => truncatedPower (b i) (s.card - 2) z /
        splineDenominator s b i) y :=
    (contDiffAt_truncatedPower (b i) y _ (hy i hi)).div_const _
  exact contDiffAt_const.mul (ContDiffAt.sum h)

private theorem splineDenominator_ne_zero (s : Finset ι) (b : ι → ℝ)
    (hb : Set.InjOn b s) {i : ι} (hi : i ∈ s) :
    splineDenominator s b i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
  exact sub_ne_zero.mpr fun he => hji (hb hi hjs he).symm

/-- Removing one knot is equivalent to multiplying each nodal term by
its difference from the removed knot. -/
theorem sum_erase_splineDenominator (s : Finset ι) (b : ι → ℝ)
    (hb : Set.InjOn b s) {a : ι} (ha : a ∈ s) (T : ι → ℝ) :
    (∑ i ∈ s.erase a, T i / splineDenominator (s.erase a) b i) =
      ∑ i ∈ s, T i * (b i - b a) / splineDenominator s b i := by
  rw [← Finset.sum_erase_add s (fun i => T i * (b i - b a) / splineDenominator s b i) ha]
  simp only [sub_self, mul_zero, zero_div, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_erase.mp hi
  have hai : a ∈ s.erase i := Finset.mem_erase.mpr ⟨Ne.symm hi'.1, ha⟩
  have hprod : splineDenominator (s.erase a) b i * (b i - b a) =
      splineDenominator s b i := by
    unfold splineDenominator
    rw [Finset.erase_right_comm]
    exact Finset.prod_erase_mul _ _ hai
  have hden := splineDenominator_ne_zero (s.erase a) b (hb.mono (Finset.erase_subset a s)) hi
  have hba : b i - b a ≠ 0 := sub_ne_zero.mpr fun he => hi'.1 (hb hi'.2 ha he)
  rw [← hprod]
  field_simp

/-- Equation (59) at every point outside the knots. The two deletions
are the first and last nodes when the row is ordered for the paper. -/
theorem deriv_explicitSpline_eq_deletions (s : Finset ι) (b : ι → ℝ)
    (hb : Set.InjOn b s) {a c : ι} (ha : a ∈ s) (hc : c ∈ s) (hac : a ≠ c)
    (hs : 3 ≤ s.card) {y : ℝ} (hy : ∀ i ∈ s, y ≠ b i) :
    deriv (explicitSpline s b) y =
      (s.card - 1 : ℕ) / (b a - b c) *
        (explicitSpline (s.erase a) b y - explicitSpline (s.erase c) b y) := by
  have hdeg : s.card - 2 = (s.card - 3) + 1 := by omega
  have hcardA : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
  have hcardC : (s.erase c).card = s.card - 1 := Finset.card_erase_of_mem hc
  let T (i : ι) := truncatedPower (b i) (s.card-3) y
  have hd (i : ι) (hi : i ∈ s) :
      HasDerivAt (fun z => truncatedPower (b i) (s.card-2) z / splineDenominator s b i)
        ((-((s.card-3 : ℕ) + 1 : ℝ) * T i) / splineDenominator s b i) y := by
    rw [hdeg]
    simpa only [div_eq_mul_inv] using
      (hasDerivAt_truncatedPower_succ (b i) y (s.card-3) (hy i hi)).mul_const
        (splineDenominator s b i)⁻¹
  have hD := (HasDerivAt.fun_sum (u := s) hd).const_mul ((s.card - 1 : ℕ) : ℝ)
  change HasDerivAt (explicitSpline s b)
    (((s.card-1 : ℕ) : ℝ) * ∑ i ∈ s, (-((s.card-3 : ℕ) + 1 : ℝ) * T i) /
      splineDenominator s b i) y at hD
  rw [hD.deriv, explicitSpline, explicitSpline, hcardA, hcardC]
  have hA : s.card - 1 - 2 = s.card - 3 := by omega
  have hN : s.card - 1 - 1 = (s.card - 3) + 1 := by omega
  rw [hA, hN]
  simp only [Nat.cast_add, Nat.cast_one]
  change _ = _ / (b a - b c) *
    (((s.card-3 : ℕ) + 1 : ℝ) * (∑ i ∈ s.erase a, T i / splineDenominator (s.erase a) b i) -
      ((s.card-3 : ℕ) + 1 : ℝ) * ∑ i ∈ s.erase c, T i / splineDenominator (s.erase c) b i)
  rw [sum_erase_splineDenominator s b hb ha, sum_erase_splineDenominator s b hb hc,
    ← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ : b a - b c ≠ 0 := sub_ne_zero.mpr fun h => hac (hb ha hc h)
  have h₂ := splineDenominator_ne_zero s b hb hi
  field_simp
  ring

/-- Equation (59) applied inside a higher derivative. Both smaller
splines are smooth near every point off the original knot set. -/
theorem iteratedDeriv_explicitSpline_eq_deletions (s : Finset ι) (b : ι → ℝ)
    (hb : Set.InjOn b s) {a c : ι} (ha : a ∈ s) (hc : c ∈ s) (hac : a ≠ c)
    (hs : 3 ≤ s.card) (r : ℕ) {y : ℝ} (hy : ∀ i ∈ s, y ≠ b i) :
    iteratedDeriv (r+1) (explicitSpline s b) y =
      (s.card - 1 : ℕ) / (b a - b c) *
        (iteratedDeriv r (explicitSpline (s.erase a) b) y -
          iteratedDeriv r (explicitSpline (s.erase c) b) y) := by
  have havoids : ∀ᶠ z in 𝓝 y, ∀ i ∈ s, z ≠ b i := by
    apply (Filter.eventually_all_finset s).mpr
    intro i hi
    exact isClosed_singleton.isOpen_compl.mem_nhds (hy i hi)
  have he : deriv (explicitSpline s b) =ᶠ[𝓝 y]
      fun z => (s.card - 1 : ℕ) / (b a - b c) *
        (explicitSpline (s.erase a) b z - explicitSpline (s.erase c) b z) := by
    filter_upwards [havoids] with z hz
    exact deriv_explicitSpline_eq_deletions s b hb ha hc hac hs hz
  have hA : ContDiffAt ℝ r (explicitSpline (s.erase a) b) y :=
    (contDiffAt_explicitSpline _ _ fun i hi => hy i (Finset.erase_subset a s hi)).of_le (by simp)
  have hC : ContDiffAt ℝ r (explicitSpline (s.erase c) b) y :=
    (contDiffAt_explicitSpline _ _ fun i hi => hy i (Finset.erase_subset c s hi)).of_le (by simp)
  rw [iteratedDeriv_succ', he.iteratedDeriv_eq r, iteratedDeriv_const_mul_field]
  change _ * iteratedDeriv r (explicitSpline (s.erase a) b - explicitSpline (s.erase c) b) y = _
  rw [iteratedDeriv_sub hA hC]

end ISDE.Approximation
