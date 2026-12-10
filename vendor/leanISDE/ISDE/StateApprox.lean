import ISDE.State
import Mathlib.Analysis.SpecificLimits.Basic

/-! Approximation by finite rows in the embedding of Definition 1.2 and (41). -/

open Filter Finset
open scoped BigOperators NNReal Topology

namespace ISDE

private noncomputable def approximationShift (a : OmegaPlus) (n : ℕ) : ℝ :=
  ((gamma a : ℝ) - ∑ i ∈ range (n + 1), (particles a).val i) / ((n : ℝ) + 1)

private theorem approximationShift_nonneg (a : OmegaPlus) (n : ℕ) :
    0 ≤ approximationShift a n :=
  div_nonneg (sub_nonneg.mpr (a.property (n + 1))) (by positivity)

/-- Truncate a state at rank `n + 1` and distribute the remaining trace equally
over that row. The entries are already in the scaling of (10). -/
noncomputable def approximateScaled (a : OmegaPlus) (n : ℕ) : WFin (n + 1) :=
  ⟨fun i => (particles a).val i + approximationShift a n,
    fun _ _ hij => add_le_add_left ((particles a).property.1 hij) _,
    fun i => add_nonneg ((particles a).property.2 i) (approximationShift_nonneg a n)⟩

/-- The trace-preserving approximation retains a strict positive start. -/
theorem approximateScaled_strict (a : OmegaPlus) (ha : IsStrict (particles a)) (n : ℕ) :
    StrictAnti (approximateScaled a n).val ∧ ∀ i, 0 < (approximateScaled a n).val i :=
  ⟨fun _ _ hij => add_lt_add_left (ha.1 hij) _,
    fun i => add_pos_of_pos_of_nonneg (ha.2 i.val) (approximationShift_nonneg a n)⟩

theorem continuous_approximateScaled (n : ℕ) : Continuous (fun a : OmegaPlus => approximateScaled a n) := by
  have hCoord (i : ℕ) : Continuous (fun a : OmegaPlus => (particles a).val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)
  have hShift : Continuous (fun a : OmegaPlus => approximationShift a n) :=
    ((continuous_subtype_val.comp continuous_gamma).sub
      (continuous_finsetSum (range (n+1)) (fun i _ => hCoord i))).div_const _
  exact (continuous_pi fun i : Fin (n+1) => (hCoord i.val).add hShift).subtype_mk _

@[simp]
theorem gamma_embedScaled_approximateScaled (a : OmegaPlus) (n : ℕ) :
    gamma (embedScaled (approximateScaled a n)) = gamma a := by
  apply Subtype.ext
  change (gamma (embedScaled (approximateScaled a n)) : ℝ) = (gamma a : ℝ)
  rw [gamma_embedScaled]
  change (∑ i : Fin (n + 1), ((particles a).val i + approximationShift a n)) = (gamma a : ℝ)
  rw [sum_add_distrib, Fin.sum_univ_eq_sum_range, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold approximationShift
  field_simp
  ring

private theorem tendsto_approximationShift (a : OmegaPlus) :
    Tendsto (approximationShift a) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (gamma a : ℝ)
  rw [mul_zero] at h
  refine squeeze_zero (approximationShift_nonneg a) (fun n => ?_) h
  have hsum : 0 ≤ ∑ i ∈ range (n + 1), (particles a).val i :=
    sum_nonneg fun i _ => (particles a).property.2 i
  rw [approximationShift, mul_one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ hsum) (by positivity)

theorem tendsto_embedScaled_approximateScaled (a : OmegaPlus) :
    Tendsto (fun n => embedScaled (approximateScaled a n)) atTop (𝓝 a) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n => (particles (embedScaled (approximateScaled a n)),
    gamma (embedScaled (approximateScaled a n)))) atTop (𝓝 (particles a, gamma a))
  apply Tendsto.prodMk_nhds
  · apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    have h : Tendsto (fun n => (particles a).val i + approximationShift a n)
        atTop (𝓝 ((particles a).val i)) := by
      simpa only [add_zero] using (tendsto_approximationShift a).const_add ((particles a).val i)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    have hi : i < n + 1 := Nat.lt_succ_of_le hn
    simp [particles, embedScaled, pad, hi, approximateScaled]
  · simpa only [gamma_embedScaled_approximateScaled] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => gamma a) atTop (𝓝 (gamma a)))

end ISDE
