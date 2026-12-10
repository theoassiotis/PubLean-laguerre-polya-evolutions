module

public import LaguerreEvolution.Internal.SimpleItoSum
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! Conditional second moments and the Brownian quadratic compensation.
These do not assert convergence of quadratic-variation sums or Itô's formula. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ}
variable (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
variable (hind : ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

include hB hBa hind in
set_option backward.isDefEq.respectTransparency false in
lemma brownian_increment_condExp_square (s t : ℝ≥0) (hst : s ≤ t) :
    P[fun ω => (B t ω - B s ω) ^ 2 | ℱ s] =ᵐ[P] fun _ => (t : ℝ) - s := by
  let X : Ω → ℝ := fun ω => B t ω - B s ω
  have hsq : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω => X ω ^ 2) :=
    (comap_measurable X).stronglyMeasurable.pow 2
  have hi := indep_of_indep_of_le_left (hind s t hst) hsq.measurable.comap_le
  have hm := (((hBa t).mono (ℱ.le t)).sub ((hBa s).mono (ℱ.le s))).pow 2
  have h := condExp_indep_eq hm.measurable.comap_le (ℱ.le s)
    (comap_measurable (fun ω => (B t ω - B s ω) ^ 2)).stronglyMeasurable hi
  rw [brownian_increment_integral_sq hB s t hst] at h
  exact h

include hB hBa hind in
set_option backward.isDefEq.respectTransparency false in
lemma brownian_square_condExp (s t : ℝ≥0) (hst : s ≤ t) :
    P[fun ω => B t ω ^ 2 | ℱ s] =ᵐ[P] fun ω => B s ω ^ 2 + ((t : ℝ) - s) := by
  have hs2 := (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hinc2 := brownian_increment_memLp_two hB s t
  have hprod : Integrable (fun ω => B s ω * (B t ω - B s ω)) P := hs2.integrable_mul hinc2
  have heq : (fun ω => B t ω ^ 2) =
      (fun ω => B s ω ^ 2 + 2 * (B s ω * (B t ω - B s ω)) + (B t ω - B s ω) ^ 2) := by
    funext ω
    ring
  rw [heq]
  have h1 := condExp_add (hs2.integrable_sq.add (hprod.const_mul 2)) hinc2.integrable_sq (ℱ s)
  have h2 := condExp_add hs2.integrable_sq (hprod.const_mul 2) (ℱ s)
  have hpull := condExp_smul (μ := P) (2 : ℝ) (fun ω => B s ω * (B t ω - B s ω)) (ℱ s)
  have hzero := predictable_brownian_step_condExp_zero hB ℱ hBa s t (B s) (hBa s) hs2 (hind s t hst)
  have hpast := condExp_of_stronglyMeasurable (ℱ.le s) ((hBa s).pow 2) hs2.integrable_sq
  simp only [Pi.add_def] at h1 h2
  simp only [Pi.smul_def, smul_eq_mul] at hpull
  change P[(fun ω => B s ω ^ 2) | ℱ s] = (fun ω => B s ω ^ 2) at hpast
  filter_upwards [h1, h2, hpull, hzero, brownian_increment_condExp_square hB ℱ hBa hind s t hst]
    with ω h1ω h2ω hpω hzω hiω
  simp only [Pi.zero_apply, hpast] at h1ω h2ω hpω hzω hiω ⊢
  rw [h1ω, h2ω, hpω, hzω, hiω]
  ring

noncomputable def brownianSquareCompensation (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => B t ω ^ 2 - (t : ℝ)

include hB hBa hind in
lemma brownianSquareCompensation_martingale : Martingale (brownianSquareCompensation B) ℱ P := by
  refine ⟨fun t => ((hBa t).pow 2).sub stronglyMeasurable_const, ?_⟩
  intro s t hst
  have hi := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.integrable_sq
  have h := condExp_sub hi (integrable_const (t : ℝ)) (ℱ s)
  rw [condExp_const (ℱ.le s)] at h
  filter_upwards [h, brownian_square_condExp hB ℱ hBa hind s t hst] with ω hω hsω
  change P[(fun ω => B t ω ^ 2) - (fun _ => (t : ℝ)) | ℱ s] ω = B s ω ^ 2 - (s : ℝ)
  simp only [Pi.sub_apply] at hω
  rw [hω, hsω]
  ring

noncomputable def brownianQuadraticSum (B : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (N : ℕ) : Ω → ℝ :=
  fun ω => ∑ i ∈ Finset.range N, (B (t (i + 1)) ω - B (t i) ω) ^ 2

omit ℱ hBa hind [IsProbabilityMeasure P] in
include hB in
lemma brownianQuadraticSum_integral (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) :
    (∫ ω, brownianQuadraticSum B t N ω ∂P) = (t N : ℝ) - t 0 := by
  change (∫ ω, ∑ i ∈ Finset.range N, (B (t (i + 1)) ω - B (t i) ω) ^ 2 ∂P) = _
  rw [integral_finsetSum _ (fun i _ => (brownian_increment_memLp_two hB (t i) (t (i + 1))).integrable_sq)]
  simp_rw [brownian_increment_integral_sq hB _ _ (ht (Nat.le_succ _))]
  exact Finset.sum_range_sub (fun i => (t i : ℝ)) N

omit hB ℱ hBa hind [IsProbabilityMeasure P] in
lemma brownian_square_mesh_identity (t : ℕ → ℝ≥0) (N : ℕ) (ω : Ω) :
    B (t N) ω ^ 2 - B (t 0) ω ^ 2 =
      2 * simpleItoSum B t (fun i => B (t i)) N ω + brownianQuadraticSum B t N ω := by
  rw [← Finset.sum_range_sub (fun i => B (t i) ω ^ 2) N]
  simp only [simpleItoSum, brownianQuadraticSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end LaguerreGeneral.Internal
