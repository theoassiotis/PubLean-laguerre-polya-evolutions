module

public import MatrixBougerol.JointSourceMatrices
public import MatrixBougerol.MultiplicativeUniqueness

/-! Matrix-native pathwise uniqueness for the actual source multiplicative
SDE. The native canonical integrals are identified with the existing literal
real-coordinate integrals before applying the proved unrestricted result. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.JointSourceMatrices
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct

namespace MatrixBougerol.MatrixMultiplicativeUniqueness

lemma continuous_coordinatesOfMatrix {n : Type*} : Continuous (coordinatesOfMatrix (n := n)) := by
  apply continuous_pi
  rintro ⟨i,j,r⟩
  exact JointSourceMatrices.continuous_entry r i j

set_option backward.isDefEq.respectTransparency false in
/-- The actual matrix-native forward integral is the literal coordinate integral. -/
lemma forwardIntegral_coordinates
    {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω - W a s ω) inferInstance) (ℱ s) P)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (r : Bool) (i j : n) :
    matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j =
      fun T ω => ∑ a, continuousLocalIto (hW a) ℱ (hWa a) (hind a)
        (fun t ω => diffusionCoordinates a (coordinatesOfMatrix (M t ω)) (i,j,r))
        (fun t => (lipschitzWith_diffusionCoordinate a (i,j,r)).continuous.comp_stronglyMeasurable
          (continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t)))
        (hMc.mono fun _ hc => (lipschitzWith_diffusionCoordinate a (i,j,r)).continuous.comp
          (continuous_coordinatesOfMatrix.comp hc)) T ω := by
  have hi := matrixIntegralValue_coordinates W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion
      diffusionCoordinates (fun a c => (lipschitzWith_diffusionCoordinate a c).continuous)
      (fun a z => matrixOfCoordinates_diffusion a z)
      (fun t ω => coordinatesOfMatrix (M t ω))
      (fun t => continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t))
      (hMc.mono fun _ hc => continuous_coordinatesOfMatrix.comp hc) r i j
  have he := matrixIntegralValue_congr_process W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion
    (fun t ω => matrixOfCoordinates (coordinatesOfMatrix (M t ω))) M
    (fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable
      (continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t))) hMa
    (hMc.mono fun _ hc => continuous_matrixOfCoordinates.comp (continuous_coordinatesOfMatrix.comp hc)) hMc
    (by funext t ω; exact matrixOfCoordinates_coordinatesOfMatrix (M t ω)) r i j
  exact he.symm.trans hi

set_option backward.isDefEq.respectTransparency false in
/-- Two actual native forward solutions driven by the same Brownian family
and starting at I are indistinguishable, without a moment restriction. -/
theorem matrix_multiplicative_pathwise_unique
    {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω - W a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => W a t ω - W a s ω) (fun ω => W b t ω - W b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (W a t ω - W a s ω, W b t ω - W b s ω)) inferInstance) (ℱ s) P)
    (ν : ℝ) (M N : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMa : StronglyAdapted ℱ M) (hNa : StronglyAdapted ℱ N)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 1) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T)
    (hNI : ∀ r i j T, (fun ω => matrixEntryCoordinate N r i j T ω - matrixEntryCoordinate N r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • N t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion N hNa hNc r i j T) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω := by
  have hcoords (U : ℝ≥0 → Ω → Matrix n n ℂ) (hUa : StronglyAdapted ℱ U)
      (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
      (hUI : ∀ r i j T, (fun ω => matrixEntryCoordinate U r i j T ω - matrixEntryCoordinate U r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • U t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion U hUa hUc r i j T)
      (c : n × n × Bool) (T : ℝ≥0) :
      (fun ω => coordinatesOfMatrix (U T ω) c - coordinatesOfMatrix (U 0 ω) c -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), driftCoordinates ν (coordinatesOfMatrix (U u.toNNReal ω)) c) =ᵐ[P]
      fun ω => ∑ a, continuousLocalIto (hW a) ℱ (hWa a) (hind a)
        (fun t ω => diffusionCoordinates a (coordinatesOfMatrix (U t ω)) c)
        (fun t => (lipschitzWith_diffusionCoordinate a c).continuous.comp_stronglyMeasurable
          (continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hUa t)))
        (hUc.mono fun _ hc => (lipschitzWith_diffusionCoordinate a c).continuous.comp
          (continuous_coordinatesOfMatrix.comp hc)) T ω := by
    rcases c with ⟨i,j,r⟩
    have h := hUI r i j T
    rw [forwardIntegral_coordinates W hW ℱ hWa hind U hUa hUc r i j] at h
    convert h using 1
    funext ω
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by
      have he : matrixOfCoordinates (driftCoordinates ν (coordinatesOfMatrix (U u.toNNReal ω))) =
          ν • U u.toNNReal ω := by
        rw [matrixOfCoordinates_drift, matrixOfCoordinates_coordinatesOfMatrix]
      change driftCoordinates ν (coordinatesOfMatrix (U u.toNNReal ω)) (i,j,r) =
        coordinatesOfMatrix (ν • U u.toNNReal ω) (i,j,r)
      rw [← he]
      exact (entry_matrixOfCoordinates _ r i j).symm
  have heq := MultiplicativeUniqueness.multiplicative_pathwise_unique W hW ℱ hWa hind hcross hjoint ν
    (fun t ω => coordinatesOfMatrix (M t ω)) (fun t ω => coordinatesOfMatrix (N t ω))
    (fun t => continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t))
    (fun t => continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hNa t))
    (hMc.mono fun _ hc => continuous_coordinatesOfMatrix.comp hc)
    (hNc.mono fun _ hc => continuous_coordinatesOfMatrix.comp hc)
    (hM0.mono fun ω h => by simpa only [matrixOfCoordinates_coordinatesOfMatrix] using h)
    (hN0.mono fun ω h => by simpa only [matrixOfCoordinates_coordinatesOfMatrix] using h)
    (hcoords M hMa hMc hMI) (hcoords N hNa hNc hNI)
  filter_upwards [heq] with ω hω
  intro t
  simpa only [matrixOfCoordinates_coordinatesOfMatrix] using congrArg matrixOfCoordinates (hω t)

end MatrixBougerol.MatrixMultiplicativeUniqueness
