module

public import InterlacingDiffusions.Analysis.ConvergenceChangeMeasure
public import LaguerreEvolution.Internal.UniformItoSumLimit
public import LaguerreEvolution.Internal.ContinuousAdaptedDensity
import Mathlib.Tactic

/-! Actual bounded canonical Brownian integral agreement under an absolutely
continuous change of law preserving the Brownian input on the same filtration.
Both integrals are identified by the same literal left sums; their agreement
is a conclusion. This is an input to the Y-only h-change in Theorem 2.19. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Actual literal uniform left sums converge in probability to any canonical
terminal integral representing the given bounded continuous integrand. -/
theorem uniformItoSum_tendstoInMeasure_of_terminal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C T : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (H : predictableL2Closure ℱ P)
    (hH : (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T) :
    TendstoInMeasure P
      (fun n => simpleItoSum B (uniformItoTime T n)
        (fun i => K (uniformItoTime T n i)) (n + 1)) atTop
      (fun ω => itoTerminalIsometry hB ℱ hBa hind H ω) := by
  have he : H = continuousAdaptedInput ℱ K hKa hKc C T hKb :=
    Subtype.ext (Lp.ext (hH.trans
      (continuousAdaptedInput_coeFn ℱ K hKa hKc C T hKb).symm))
  subst H
  apply TendstoInMeasure.congr
    (fun n => (uniformItoSumLp_coeFn hB ℱ hind K hKa
      (boundedAdapted_memLp_two ℱ K hKa C hKb) T n)) ae_eq_rfl
  exact tendstoInMeasure_of_tendsto_Lp
    (continuousAdapted_uniformItoSum_tendsto hB ℱ hBa hind K hKa hKc C T hKb)

/-- Actual canonical integrals under P and Q agree Q-almost surely. The same
Brownian input and filtration are required under both laws. -/
theorem itoTerminal_absolutelyContinuous_agreement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} (hBP : IsPreBrownianReal B P) (hBQ : IsPreBrownianReal B Q)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hindP : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hindQ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C T : ℝ≥0)
    (hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (HP : predictableL2Closure ℱ P) (HQ : predictableL2Closure ℱ Q)
    (hHP : (HP.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K T)
    (hHQ : (HQ.val : ℝ × Ω → ℝ) =ᵐ[volume.prod Q] horizonIntegrand K T) :
    (fun ω => itoTerminalIsometry hBP ℱ hBa hindP HP ω) =ᵐ[Q]
      (fun ω => itoTerminalIsometry hBQ ℱ hBa hindQ HQ ω) := by
  let S := fun n => simpleItoSum B (uniformItoTime T n)
    (fun i => K (uniformItoTime T n i)) (n + 1)
  have hSP := uniformItoSum_tendstoInMeasure_of_terminal hBP ℱ hBa hindP K hKa hKc C T hKb HP hHP
  have hSQ := uniformItoSum_tendstoInMeasure_of_terminal hBQ ℱ hBa hindQ K hKa
    (hac.ae_le hKc) C T (hac.ae_le hKb) HQ hHQ
  have hBm (t) := (hBa t).mono (ℱ.le t)
  have hKm (t) := (hKa t).mono (ℱ.le t)
  have hSm (n : ℕ) : AEStronglyMeasurable (S n) P := by
    have hs : StronglyMeasurable (S n) := by
      change StronglyMeasurable (fun ω => ∑ i ∈ Finset.range (n + 1),
        K (uniformItoTime T n i) ω *
          (B (uniformItoTime T n (i+1)) ω - B (uniformItoTime T n i) ω))
      fun_prop
    exact hs.aestronglyMeasurable
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_absolutelyContinuous hac hSm hSP) hSQ

end InterlacingDiffusions.Stochastic
