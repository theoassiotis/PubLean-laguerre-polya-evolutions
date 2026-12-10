module

public import LaguerreEvolution.Internal.SynchronousItoDifference
public import LaguerreEvolution.Internal.JacobiAbsoluteCorrection
import Mathlib.Tactic

/-! Actual smooth Itô identities for two cube-valued scalar processes driven
by the same Brownian motion, with literal Jacobi diffusion and local L¹ drift.
The drifts may be the singular coordinate drifts; no drift expectation bound
or stochastic uniqueness conclusion is assumed or asserted. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_smooth_difference_ito {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (X Y a b : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
    (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : ℝ) 1)
    (hXI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω)) S ∧
        (fun ω => X S ω - X 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H)
    (hYI : ∀ S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω)) S ∧
        (fun ω => Y S ω - Y 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) (n : ℕ) :
    ∃ I : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ I ∧ Martingale I ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧ (∀ t, MemLp (I t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => dyadicAbsoluteSlope n (X t ω - Y t ω) *
              (jacobiItoDiffusion (X t ω) - jacobiItoDiffusion (Y t ω))) T ∧
              I T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        ∀ᵐ ω ∂P, ∀ T,
          dyadicAbsolute n (X T ω - Y T ω) - dyadicAbsolute n (X 0 ω - Y 0 ω) = I T ω +
            (∫ r in Ioc (0 : ℝ) (T : ℝ), dyadicAbsoluteSlope n (X r.toNNReal ω - Y r.toNNReal ω) *
              (a r.toNNReal ω - b r.toNNReal ω)) +
            (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
              dyadicAbsoluteCurvature n (X r.toNNReal ω - Y r.toNNReal ω) *
                (jacobiItoDiffusion (X r.toNNReal ω) - jacobiItoDiffusion (Y r.toNNReal ω)) ^ 2) ∧
          0 ≤ (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
            dyadicAbsoluteCurvature n (X r.toNNReal ω - Y r.toNNReal ω) *
              (jacobiItoDiffusion (X r.toNNReal ω) - jacobiItoDiffusion (Y r.toNNReal ω)) ^ 2) ∧
          (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
            dyadicAbsoluteCurvature n (X r.toNNReal ω - Y r.toNNReal ω) *
              (jacobiItoDiffusion (X r.toNNReal ω) - jacobiItoDiffusion (Y r.toNNReal ω)) ^ 2) ≤
            4 * T / (n + 1 : ℝ) := by
  let Z := fun t ω => X t ω - Y t ω
  let K := fun t ω => jacobiItoDiffusion (X t ω) - jacobiItoDiffusion (Y t ω)
  have hZa : StronglyAdapted ℱ Z := fun t => (hXa t).sub (hYa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hXc, hYc] with ω hx hy
    exact hx.sub hy
  have hab : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω - b r.toNNReal ω) volume s t := by
    filter_upwards [ha, hb] with ω haω hbω
    exact fun s t => (haω s t).sub (hbω s t)
  have hKa : StronglyAdapted ℱ K := fun t =>
    (jacobiItoDiffusion_continuous.comp_stronglyMeasurable (hXa t)).sub
      (jacobiItoDiffusion_continuous.comp_stronglyMeasurable (hYa t))
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := by
    filter_upwards [hXc, hYc] with ω hx hy
    exact (jacobiItoDiffusion_continuous.comp hx).sub (jacobiItoDiffusion_continuous.comp hy)
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ ((2 : ℝ≥0) : ℝ) := by
    filter_upwards [hX, hY] with ω hx hy
    intro t
    change ‖jacobiItoDiffusion (X t ω) - jacobiItoDiffusion (Y t ω)‖ ≤ (2 : ℝ)
    exact (norm_sub_le _ _).trans (by linarith [jacobiItoDiffusion_bound _ (hx t), jacobiItoDiffusion_bound _ (hy t)])
  have hZI := scalar_ito_representation_sub hB.toIsPreBrownianReal ℱ hBa hind X Y a b
    (fun t ω => jacobiItoDiffusion (X t ω)) (fun t ω => jacobiItoDiffusion (Y t ω)) ha hb hXI hYI
  let C₂ : ℝ≥0 := ⟨(∑ k ∈ Finset.range (n + 1), 1 / absoluteScale (k + 1)) / (n + 1 : ℝ), by
    exact div_nonneg (Finset.sum_nonneg fun k _ => (one_div_pos.mpr (absoluteScale_pos _)).le) (by positivity)⟩
  have h₁ : ∀ᵐ ω ∂P, ∀ t, ‖deriv (dyadicAbsolute n) (Z t ω)‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    exact Eventually.of_forall fun ω t => by
      simpa only [deriv_dyadicAbsolute, Real.norm_eq_abs, NNReal.coe_one] using dyadicAbsoluteSlope_abs_le_one n (Z t ω)
  have h₂ : ∀ᵐ ω ∂P, ∀ t, ‖iteratedDeriv 2 (dyadicAbsolute n) (Z t ω)‖ ≤ (C₂ : ℝ) := by
    exact Eventually.of_forall fun ω t => by
      rw [iteratedDeriv_two_dyadicAbsolute, Real.norm_eq_abs,
        abs_of_nonneg (dyadicAbsoluteCurvature_nonneg n (Z t ω))]
      exact dyadicAbsoluteCurvature_le n (Z t ω)
  obtain ⟨I, hIa, hIm, hIc, hI2, hIH, hIto⟩ := scalar_ito_C2_bounded_continuous
    hB ℱ hBa hind Z (fun t ω => a t ω - b t ω) K hZa hZc hab hKa hKc 2 hKb hZI
    (dyadicAbsolute n) (contDiff_dyadicAbsolute n) 1 C₂ h₁ h₂
  refine ⟨I, hIa, hIm, hIc, hI2, ?_, ?_⟩
  · simpa only [deriv_dyadicAbsolute, Z, K] using hIH
  · have hbound := jacobi_absolute_correction_integral_bound_ae P X Y hXc hYc hX hY
    filter_upwards [hIto, hbound] with ω hItoω hbω
    intro T
    simpa only [Z, K, deriv_dyadicAbsolute, iteratedDeriv_two_dyadicAbsolute] using
      And.intro (hItoω T) (hbω n T)

end LaguerreGeneral.Internal
