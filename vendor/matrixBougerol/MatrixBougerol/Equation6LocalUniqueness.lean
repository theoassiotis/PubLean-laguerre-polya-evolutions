module

public import MatrixBougerol.Equation6L2Uniqueness
public import MatrixBougerol.GeneralLocalSDEUniqueness

/-! Unrestricted continuous canonical-local pathwise uniqueness for equation (6).
The full Brownian model includes genuine mixed-driver and joint-past conditions;
no state moment class is an input. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.Equation6CoordinateLipschitz
open MatrixBougerol.Equation6L2Construction MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixProcessItoProduct
open MatrixBougerol.MatrixRotationSubstitution MatrixBougerol.VariationIto
open MatrixBougerol.FiniteBrownianFiltration

namespace MatrixBougerol.Equation6LocalUniqueness

variable {n Ω : Type*} [Fintype n] [DecidableEq n]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ}
  (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : ∀ a, StronglyAdapted ℱ (B a))
  (hind : ∀ a s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
    IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
  (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
    (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (ℱ s) P)

include hcross hjoint in
set_option backward.isDefEq.respectTransparency false in
/-- The source square-root SDE is pathwise unique among continuous adapted
Hermitian canonical-local solutions with the same deterministic start.
Lipschitz constants and the no-moment comparison are proved dependencies. -/
theorem equation6_pathwise_unique (s : ℂ) (X₀ : Matrix n n ℂ)
    (X Y : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hXH : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian)
    (hYH : ∀ᵐ ω ∂P, ∀ t, (Y t ω).IsHermitian)
    (hX0 : X 0 =ᵐ[P] fun _ => X₀) (hY0 : Y 0 =ᵐ[P] fun _ => X₀)
    (hXI : ∀ r i j T, (fun ω => matrixEntryCoordinate X r i j T ω -
      matrixEntryCoordinate X r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hB ℱ hBa hind X hXa hXc r i j T)
    (hYI : ∀ r i j T, (fun ω => matrixEntryCoordinate Y r i j T ω -
      matrixEntryCoordinate Y r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hB ℱ hBa hind Y hYa hYc r i j T) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  let FX := fun t ω => flattenMatrixLinear (X t ω)
  let FY := fun t ω => flattenMatrixLinear (Y t ω)
  have hFXa : StronglyAdapted ℱ FX := fun t => (flattenMatrixLinear (n := n)).continuous.comp_stronglyMeasurable (hXa t)
  have hFYa : StronglyAdapted ℱ FY := fun t => (flattenMatrixLinear (n := n)).continuous.comp_stronglyMeasurable (hYa t)
  have hFXc : ∀ᵐ ω ∂P, Continuous (fun t => FX t ω) :=
    hXc.mono fun _ hc => (flattenMatrixLinear (n := n)).continuous.comp hc
  have hFYc : ∀ᵐ ω ∂P, Continuous (fun t => FY t ω) :=
    hYc.mono fun _ hc => (flattenMatrixLinear (n := n)).continuous.comp hc
  have hFXeq := source_residual_to_flattened hB ℱ hBa hind s X₀ X hXa hXc hXH hX0 hXI
  have hFYeq := source_residual_to_flattened hB ℱ hBa hind s X₀ Y hYa hYc hYH hY0 hYI
  have heq := GeneralLocalSDEUniqueness.globally_lipschitz_pathwise_unique
    (Fintype.card (n × n × Bool)) (Fintype.card (n × n × Bool))
    (fun a => B (coordinateEquiv.symm a)) (fun a => hB (coordinateEquiv.symm a)) ℱ
    (fun a => hBa (coordinateEquiv.symm a)) (fun a => hind (coordinateEquiv.symm a))
    (fun a b hab u v huv => hcross (coordinateEquiv.symm a) (coordinateEquiv.symm b)
      (fun he => hab ((coordinateEquiv (n := n)).symm.injective he)) u v huv)
    (fun a b hab u v huv => hjoint (coordinateEquiv.symm a) (coordinateEquiv.symm b)
      (fun he => hab ((coordinateEquiv (n := n)).symm.injective he)) u v huv)
    (flattenedDrift s) flattenedDiffusion (driftLipschitz (n := n) s) (diffusionLipschitz (n := n))
    (lipschitzWith_flattenedDrift s) lipschitzWith_flattenedDiffusion
    (fun _ => flattenMatrixLinear X₀) FX FY hFXa hFYa hFXc hFYc hFXeq hFYeq
  filter_upwards [heq] with ω hω t
  have hcoords : coordinatesOfMatrix (X t ω) = coordinatesOfMatrix (Y t ω) := by
    funext c
    have hc := congrFun (hω t) (coordinateEquiv c)
    change coordinatesOfMatrix (X t ω) (coordinateEquiv.symm (coordinateEquiv c)) =
      coordinatesOfMatrix (Y t ω) (coordinateEquiv.symm (coordinateEquiv c)) at hc
    simpa only [Equiv.symm_apply_apply] using hc
  simpa only [matrixOfCoordinates_coordinatesOfMatrix] using congrArg matrixOfCoordinates hcoords



/-- Source natural-filtration uniqueness: every standing filtration and mixed
condition is derived from the independent Brownian whole-coordinate paths. -/
theorem natural_equation6_pathwise_unique
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
 (s : ℂ) (X₀ : Matrix n n ℂ)
    (X Y : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted (naturalFiltration mB) X) (hYa : StronglyAdapted (naturalFiltration mB) Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hXH : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian)
    (hYH : ∀ᵐ ω ∂P, ∀ t, (Y t ω).IsHermitian)
    (hX0 : X 0 =ᵐ[P] fun _ => X₀) (hY0 : Y 0 =ᵐ[P] fun _ => X₀)
    (hXI : ∀ r i j T, (fun ω => matrixEntryCoordinate X r i j T ω -
      matrixEntryCoordinate X r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB) (fun a s t hst => coordinate_increment_indep_past (s := s) (t := t)
        (fun a => (hB a).toIsPreBrownianReal) mB hpath a hst) X hXa hXc r i j T)
    (hYI : ∀ r i j T, (fun ω => matrixEntryCoordinate Y r i j T ω -
      matrixEntryCoordinate Y r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB) (fun a s t hst => coordinate_increment_indep_past (s := s) (t := t)
        (fun a => (hB a).toIsPreBrownianReal) mB hpath a hst) Y hYa hYc r i j T) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  have hc a b (hab : a ≠ b) u v (_ : u ≤ v) := distinct_increment_indepFun hpath a b hab u v
  have hj a b (_ : a ≠ b) u v (huv : u ≤ v) := pair_increment_indep_past
    (fun a => (hB a).toIsPreBrownianReal) mB hpath a b huv
  exact equation6_pathwise_unique hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
    (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv)
    hc hj s X₀ X Y hXa hYa hXc hYc hXH hYH hX0 hY0 hXI hYI

end MatrixBougerol.Equation6LocalUniqueness
