module

public import MatrixBougerol.GeneralInitialBougerolLawSource
public import MatrixBougerol.InvariantLimit

/-! Probability adapters from the matrix-valued common source limit to the
intrinsic Hermitian state space. No invariant law is asserted here. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Topology Matrix.Norms.L2Operator BoundedContinuousFunction
open MatrixBougerol.Equation6CoordinateLipschitz

namespace MatrixBougerol.Equation6InvariantIdentificationBasic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A genuine continuous retraction onto Hermitian matrices. -/
noncomputable def hermitianRetraction (A : Matrix n n ℂ) : selfAdjoint (Matrix n n ℂ) :=
  ⟨hermitianProjection A, (hermitianProjection_isHermitian A).isSelfAdjoint⟩

omit [DecidableEq n] in
theorem continuous_hermitianRetraction : Continuous (hermitianRetraction (n := n)) :=
  (projectionLinear (n := n)).continuous.subtype_mk _

omit [Fintype n] [DecidableEq n] in
theorem hermitianRetraction_coe (H : selfAdjoint (Matrix n n ℂ)) :
    hermitianRetraction (H : Matrix n n ℂ) = H := by
  apply Subtype.ext
  exact hermitianProjection_eq _ H.property.isHermitian

omit [Fintype n] [DecidableEq n] in
theorem hermitianRetraction_of_hermitian (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    hermitianRetraction A = ⟨A, hA.isSelfAdjoint⟩ := by
  apply Subtype.ext
  exact hermitianProjection_eq _ hA

omit [DecidableEq n] in
/-- Ambient matrix weak convergence lifts to the intrinsic Hermitian space.
The target is the literal Hermitian version of the same random matrix. -/
theorem hermitian_tendstoInDistribution_of_matrix
    {ι Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Y : ι → Ω → selfAdjoint (Matrix n n ℂ)) (Z : Ω' → Matrix n n ℂ)
    (hZH : ∀ ω, (Z ω).IsHermitian) (l : Filter ι)
    (hd : TendstoInDistribution (fun t ω => (Y t ω : Matrix n n ℂ)) l Z (fun _ => P) Q) :
    TendstoInDistribution Y l (fun ω => (⟨Z ω, (hZH ω).isSelfAdjoint⟩ : selfAdjoint (Matrix n n ℂ)))
      (fun _ => P) Q := by
  have hh := hd.continuous_comp (continuous_hermitianRetraction (n := n))
  convert hh using 1
  · funext t ω
    exact (hermitianRetraction_coe (Y t ω)).symm
  · funext ω
    exact (hermitianRetraction_of_hermitian (Z ω) (hZH ω)).symm

omit [DecidableEq n] in
/-- The bounded-continuous test formulation, including the actual pushforward
limit measure, is obtained from the proved intrinsic weak convergence. -/
theorem integral_tendsto_of_hermitian_matrix_law
    {ι Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Y : ι → Ω → selfAdjoint (Matrix n n ℂ)) (Z : Ω' → Matrix n n ℂ)
    (hZH : ∀ ω, (Z ω).IsHermitian) (hZ : Measurable Z) (l : Filter ι)
    (hd : TendstoInDistribution (fun t ω => (Y t ω : Matrix n n ℂ)) l Z (fun _ => P) Q)
    (f : selfAdjoint (Matrix n n ℂ) →ᵇ ℝ) :
    Tendsto (fun t => ∫ y, f y ∂P.map (Y t)) l
      (nhds (∫ y, f y ∂Q.map (fun ω => (⟨Z ω, (hZH ω).isSelfAdjoint⟩ : selfAdjoint (Matrix n n ℂ))))) := by
  let ZH : Ω' → selfAdjoint (Matrix n n ℂ) := fun ω => ⟨Z ω, (hZH ω).isSelfAdjoint⟩
  have hZm : Measurable ZH := hZ.subtype_mk
  have hh := hermitian_tendstoInDistribution_of_matrix Y Z hZH l hd
  have he := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hh.forall_aemeasurable hh.aemeasurable_limit).mp hh f
  have hleft t : (∫ y, f y ∂P.map (Y t)) = ∫ ω, f (Y t ω) ∂P :=
    integral_map (hh.forall_aemeasurable t) f.continuous.measurable.aestronglyMeasurable
  have hright : (∫ y, f y ∂Q.map ZH) = ∫ ω, f (ZH ω) ∂Q :=
    integral_map hZm.aemeasurable f.continuous.measurable.aestronglyMeasurable
  change Tendsto (fun t => ∫ y, f y ∂P.map (Y t)) l (nhds (∫ y, f y ∂Q.map ZH))
  simpa only [hleft, hright] using he

end MatrixBougerol.Equation6InvariantIdentificationBasic
