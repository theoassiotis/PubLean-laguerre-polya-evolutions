module

public import MatrixBougerol.GeneralL2SDEUniqueness
public import MatrixBougerol.Equation6L2Construction
public import MatrixBougerol.MatrixRotationSubstitution
public import MatrixBougerol.VariationIto

/-!
Pathwise uniqueness for the actual Hermitian matrix equation (6), in the
explicit uniform finite-prefix expected-L² state class. Global real-coordinate
Lipschitz constants are derived, and source/model integrals are identified only
on the proved almost-sure Hermitian paths.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.Equation6CoordinateLipschitz
open MatrixBougerol.Equation6L2Construction MatrixBougerol.GeneralL2SDEUniqueness
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixProcessItoProduct
open MatrixBougerol.MatrixRotationSubstitution MatrixBougerol.VariationIto
open MatrixBougerol.ContinuousLocalItoLocality

namespace MatrixBougerol.Equation6L2Uniqueness

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The literal finite-coordinate flattening, as a genuine continuous linear map. -/
noncomputable def flattenMatrixLinear : Matrix n n ℂ →L[ℝ] (Fin (Fintype.card (n × n × Bool)) → ℝ) :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (coordinateEquiv.symm i)).comp coordinatesLinear

omit [DecidableEq n] in
lemma unflatten_flattenMatrix (A : Matrix n n ℂ) :
    unflatten (flattenMatrixLinear A) = coordinatesOfMatrix A := by
  funext c
  simp only [unflatten, flattenMatrixLinear, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Equiv.symm_apply_apply]
  rfl

omit [DecidableEq n] in
lemma projected_flattenMatrix (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    projectedMatrix (unflatten (flattenMatrixLinear A)) = A := by
  rw [unflatten_flattenMatrix]
  change hermitianProjection (matrixOfCoordinates (coordinatesOfMatrix A)) = A
  rw [matrixOfCoordinates_coordinatesOfMatrix, hermitianProjection_eq A hA]

lemma flattenedDrift_eq_source (s : ℂ) (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (i : Fin (Fintype.card (n × n × Bool))) :
    flattenedDrift s (flattenMatrixLinear A) i =
      coordinatesOfMatrix (SDECoefficients.drift s A) (coordinateEquiv.symm i) := by
  change coordinatesOfMatrix (SDECoefficients.drift s (projectedMatrix (unflatten (flattenMatrixLinear A)))) _ = _
  rw [projected_flattenMatrix A hA]

lemma flattenedDiffusion_eq_source (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (i a : Fin (Fintype.card (n × n × Bool))) :
    flattenedDiffusion (flattenMatrixLinear A) i a =
      coordinatesOfMatrix (equation6Coefficient A (coordinateEquiv.symm a)) (coordinateEquiv.symm i) := by
  change coordinatesOfMatrix (SDECoefficients.diffusionDirection _
    (projectedMatrix (unflatten (flattenMatrixLinear A)))) _ = _
  rw [projected_flattenMatrix A hA]
  rfl

lemma flattenMatrix_moment_class {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (hX2 : ∀ t, MemLp (X t) 2 P)
    (hXcap : ∀ T, ∃ A : ℝ≥0, ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ (A : ℝ)) :
    (∀ t, MemLp (fun ω => flattenMatrixLinear (X t ω)) 2 P) ∧
    ∀ T, ∃ A : ℝ≥0, ∀ t, t ≤ T →
      (∫ ω, ‖flattenMatrixLinear (X t ω)‖ ^ 2 ∂P) ≤ (A : ℝ) := by
  have hF2 t := (hX2 t).continuousLinearMap_comp (flattenMatrixLinear (n := n))
  refine ⟨hF2, fun T => ?_⟩
  obtain ⟨A, hA⟩ := hXcap T
  refine ⟨‖(flattenMatrixLinear (n := n))‖₊ ^ 2 * A, fun t ht => ?_⟩
  calc
    _ ≤ ∫ ω, ‖(flattenMatrixLinear (n := n))‖ ^ 2 * ‖X t ω‖ ^ 2 ∂P := by
      apply integral_mono (hF2 t).norm.integrable_sq ((hX2 t).norm.integrable_sq.const_mul _)
      intro ω
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        ((flattenMatrixLinear (n := n)).le_opNorm (X t ω)) 2
    _ = ‖(flattenMatrixLinear (n := n))‖ ^ 2 * ∫ ω, ‖X t ω‖ ^ 2 ∂P := integral_const_mul _ _
    _ ≤ _ := by
      simpa only [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm] using
        mul_le_mul_of_nonneg_left (hA t ht) (sq_nonneg ‖(flattenMatrixLinear (n := n))‖)

section Integral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)

/-- The literal source equation-(6) canonical matrix noise sum. -/
noncomputable def equation6ItoSum (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) : Bool → n → n → ℝ≥0 → Ω → ℝ :=
  coordinateItoSum hB ℱ hBa hind (fun a t ω => equation6Coefficient (X t ω) a)
    (fun a t => (continuous_equation6Coefficient a).comp_stronglyMeasurable (hXa t))
    (fun a => hXc.mono fun _ hc => (continuous_equation6Coefficient a).comp hc)

/-- The literal paper-root canonical sum agrees with the globally continuous
extension on actual Hermitian paths, for arbitrary supplied coordinate versions. -/
theorem paper_equation6ItoSum_eq (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXH : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian)
    (hPa : ∀ a r i j, StronglyAdapted ℱ (matrixEntryCoordinate
      (fun t ω => paperDiffusion a (X t ω)) r i j))
    (hPc : ∀ a r i j, ∀ᵐ ω ∂P, Continuous (fun t =>
      matrixEntryCoordinate (fun t ω => paperDiffusion a (X t ω)) r i j t ω)) :
    ∀ᵐ ω ∂P, ∀ T r i j,
      (∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (matrixEntryCoordinate (fun t ω => paperDiffusion a (X t ω)) r i j)
        (hPa a r i j) (hPc a r i j) T ω) = equation6ItoSum hB ℱ hBa hind X hXa hXc r i j T ω := by
  have hInt a r i j := continuousLocalIto_indistinguishable (hB a) ℱ (hBa a) (hind a)
    (matrixEntryCoordinate (fun t ω => paperDiffusion a (X t ω)) r i j)
    (matrixEntryCoordinate (fun t ω => equation6Coefficient (X t ω) a) r i j)
    (hPa a r i j) (equation6_coordinate_adapted ℱ X hXa a r i j)
    (hPc a r i j) (equation6_coordinate_continuous X hXc a r i j)
    (hXH.mono fun ω hh t => by
      have he : paperDiffusion a (X t ω) = equation6Coefficient (X t ω) a :=
        (equation6Coefficient_eq_paper (X t ω) (hh t) a).symm
      exact congrArg (fun A : Matrix n n ℂ => if r then (A i j).im else (A i j).re) he)
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun r =>
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hInt a r i))))] with ω hi
  intro T r i j
  exact Finset.sum_congr rfl fun a _ => hi a r i j T

set_option backward.isDefEq.respectTransparency false in
/-- Transfer a genuine source residual to the globally Lipschitz flattened
model. The only source/model identification is on the supplied Hermitian event. -/
theorem source_residual_to_flattened (s : ℂ) (X₀ : Matrix n n ℂ)
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXH : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian) (hX0 : X 0 =ᵐ[P] fun _ => X₀)
    (hXI : ∀ r i j T, (fun ω => matrixEntryCoordinate X r i j T ω -
      matrixEntryCoordinate X r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hB ℱ hBa hind X hXa hXc r i j T) :
    ∀ i T, (fun ω => flattenMatrixLinear (X T ω) i) =ᵐ[P] fun ω =>
      flattenMatrixLinear X₀ i +
      (∫ u in Ioc (0 : ℝ) (T : ℝ), flattenedDrift s (flattenMatrixLinear (X u.toNNReal ω)) i) +
      ∑ a, continuousLocalIto (hB (coordinateEquiv.symm a)) ℱ (hBa (coordinateEquiv.symm a))
        (hind (coordinateEquiv.symm a)) (fun t ω => flattenedDiffusion (flattenMatrixLinear (X t ω)) i a)
        (fun t => (lipschitzWith_flattenedDiffusion i a).continuous.comp_stronglyMeasurable
          ((flattenMatrixLinear (n := n)).continuous.comp_stronglyMeasurable (hXa t)))
        (hXc.mono fun _ hc => (lipschitzWith_flattenedDiffusion i a).continuous.comp
          ((flattenMatrixLinear (n := n)).continuous.comp hc)) T ω := by
  let FX := fun t ω => flattenMatrixLinear (X t ω)
  have hFXa : StronglyAdapted ℱ FX := fun t => (flattenMatrixLinear (n := n)).continuous.comp_stronglyMeasurable (hXa t)
  have hFXc : ∀ᵐ ω ∂P, Continuous (fun t => FX t ω) :=
    hXc.mono fun _ hc => (flattenMatrixLinear (n := n)).continuous.comp hc
  have hIeq i a := continuousLocalIto_indistinguishable (hB (coordinateEquiv.symm a)) ℱ
    (hBa (coordinateEquiv.symm a)) (hind (coordinateEquiv.symm a))
    (fun t ω => flattenedDiffusion (FX t ω) i a)
    (matrixEntryCoordinate (fun t ω => equation6Coefficient (X t ω) (coordinateEquiv.symm a))
      (coordinateEquiv.symm i).2.2 (coordinateEquiv.symm i).1 (coordinateEquiv.symm i).2.1)
    (fun t => (lipschitzWith_flattenedDiffusion i a).continuous.comp_stronglyMeasurable (hFXa t))
    (equation6_coordinate_adapted ℱ X hXa _ _ _ _)
    (hFXc.mono fun _ hc => (lipschitzWith_flattenedDiffusion i a).continuous.comp hc)
    (equation6_coordinate_continuous X hXc _ _ _ _)
    (hXH.mono fun ω h t => flattenedDiffusion_eq_source (X t ω) (h t) i a)
  intro i T
  filter_upwards [hXI (coordinateEquiv.symm i).2.2 (coordinateEquiv.symm i).1
    (coordinateEquiv.symm i).2.1 T, hXH, hX0, ae_all_iff.mpr (hIeq i)] with ω hx hh hz hi
  have hsum : (∑ a, continuousLocalIto (hB (coordinateEquiv.symm a)) ℱ (hBa (coordinateEquiv.symm a))
      (hind (coordinateEquiv.symm a)) (fun t ω => flattenedDiffusion (FX t ω) i a)
      (fun t => (lipschitzWith_flattenedDiffusion i a).continuous.comp_stronglyMeasurable (hFXa t))
      (hFXc.mono fun _ hc => (lipschitzWith_flattenedDiffusion i a).continuous.comp hc) T ω) =
      equation6ItoSum hB ℱ hBa hind X hXa hXc (coordinateEquiv.symm i).2.2
        (coordinateEquiv.symm i).1 (coordinateEquiv.symm i).2.1 T ω := by
    rw [equation6ItoSum, coordinateItoSum, ← (coordinateEquiv (n := n)).symm.sum_comp]
    exact Finset.sum_congr rfl fun a _ => hi a T
  have hd : (fun u : ℝ => flattenedDrift s (FX u.toNNReal ω) i) = fun u =>
      matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X t ω)) (coordinateEquiv.symm i).2.2
        (coordinateEquiv.symm i).1 (coordinateEquiv.symm i).2.1 u.toNNReal ω := by
    funext u
    exact flattenedDrift_eq_source s (X u.toNNReal ω) (hh u.toNNReal) i
  change FX T ω i = _
  rw [hsum, hd]
  change coordinatesOfMatrix (X T ω) (coordinateEquiv.symm i) = _
  have h0 : matrixEntryCoordinate X (coordinateEquiv.symm i).2.2 (coordinateEquiv.symm i).1
      (coordinateEquiv.symm i).2.1 0 ω = flattenMatrixLinear X₀ i := by
    change coordinatesOfMatrix (X 0 ω) (coordinateEquiv.symm i) = coordinatesOfMatrix X₀ (coordinateEquiv.symm i)
    rw [hz]
  rw [h0] at hx
  change coordinatesOfMatrix (X T ω) (coordinateEquiv.symm i) - flattenMatrixLinear X₀ i - _ = _ at hx
  linarith only [hx]

set_option backward.isDefEq.respectTransparency false in
/-- Actual source equation-(6) pathwise uniqueness in the explicit uniform
finite-prefix expected-L² matrix solution class. This is not unrestricted
local-solution uniqueness. All coefficient Lipschitz inputs are proved upstream. -/
theorem equation6_pathwise_unique_in_uniformL2 (s : ℂ) (X₀ : Matrix n n ℂ)
    (X Y : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hXH : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian)
    (hYH : ∀ᵐ ω ∂P, ∀ t, (Y t ω).IsHermitian)
    (hX0 : X 0 =ᵐ[P] fun _ => X₀) (hY0 : Y 0 =ᵐ[P] fun _ => X₀)
    (hX2 : ∀ t, MemLp (X t) 2 P) (hY2 : ∀ t, MemLp (Y t) 2 P)
    (hXcap : ∀ T, ∃ A : ℝ≥0, ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ (A : ℝ))
    (hYcap : ∀ T, ∃ A : ℝ≥0, ∀ t, t ≤ T → (∫ ω, ‖Y t ω‖ ^ 2 ∂P) ≤ (A : ℝ))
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
  obtain ⟨hFX2, hFXcap⟩ := flattenMatrix_moment_class X hX2 hXcap
  obtain ⟨hFY2, hFYcap⟩ := flattenMatrix_moment_class Y hY2 hYcap
  have hFXeq := source_residual_to_flattened hB ℱ hBa hind s X₀ X hXa hXc hXH hX0 hXI
  have hFYeq := source_residual_to_flattened hB ℱ hBa hind s X₀ Y hYa hYc hYH hY0 hYI
  have heq := globally_lipschitz_pathwise_unique_in_uniformL2
    (Fintype.card (n × n × Bool)) (Fintype.card (n × n × Bool))
    (fun a => B (coordinateEquiv.symm a)) (fun a => hB (coordinateEquiv.symm a)) ℱ
    (fun a => hBa (coordinateEquiv.symm a)) (fun a => hind (coordinateEquiv.symm a))
    (flattenedDrift s) flattenedDiffusion (driftLipschitz (n := n) s) (diffusionLipschitz (n := n))
    (lipschitzWith_flattenedDrift s) lipschitzWith_flattenedDiffusion
    (fun _ => flattenMatrixLinear X₀) FX FY hFXa hFYa hFXc hFYc hFX2 hFY2 hFXcap hFYcap hFXeq hFYeq
  filter_upwards [heq] with ω hω t
  have hcoords : coordinatesOfMatrix (X t ω) = coordinatesOfMatrix (Y t ω) := by
    funext c
    have hc := congrFun (hω t) (coordinateEquiv c)
    change coordinatesOfMatrix (X t ω) (coordinateEquiv.symm (coordinateEquiv c)) =
      coordinatesOfMatrix (Y t ω) (coordinateEquiv.symm (coordinateEquiv c)) at hc
    simpa only [Equiv.symm_apply_apply] using hc
  simpa only [matrixOfCoordinates_coordinatesOfMatrix] using congrArg matrixOfCoordinates hcoords

end Integral

end MatrixBougerol.Equation6L2Uniqueness
