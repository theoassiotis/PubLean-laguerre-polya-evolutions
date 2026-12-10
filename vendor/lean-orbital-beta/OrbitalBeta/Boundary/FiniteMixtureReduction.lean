module

public import OrbitalBeta.Boundary.ExtremalDisintegration
public import OrbitalBeta.Boundary.FiniteCoherentOV
public import OrbitalBeta.Boundary.MixtureConstruction
public import OrbitalBeta.Foundations.ConditionalKernelMap

/-! Finite-positive mixture classification from an explicit pure classification
and eventwise measurability. Abstract decomposition and pure O-V recovery are
proved here; they are not left as extra hypotheses. The pure classification
and its measurability are explicit hypotheses of this result. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace OrbitalBeta
open Draft Foundations

theorem finite_classification_pure_ae_ovLimit (t : PositiveTheta) (pure : Omega → Law)
    (hc : Classification (.finite t) (dixonAnderson (.finite t)) pure) :
    ∀ ω, ∀ᵐ a ∂(pure ω : Measure Draft.Array), OVLimit a ω := by
  intro ω
  obtain ⟨η,hη,_⟩ := extremal_finite_unique_ov_parameter t (pure ω) (hc.1 ω)
  have hlaw := extremal_finite_bottomLaw_eq_diagonalLaw t (pure ω) (hc.1 ω) η hη
  have hpure : (arrayBottomLaw (pure ω) : Measure ℝ) = finiteDiagonalLaw t ω := by
    have h := (hc.2.2.2.2 ω).2.2 0
    change Measure.map (fun a : Draft.Array => (a 0).val 0) (pure ω : Measure Draft.Array) = _
    convert h using 1
    congr 1
    funext a
    change (a 0).val 0 = ∑ j : Fin 1, (a 0).val j
    rw [Fin.sum_univ_one]
  have hηω : η = ω := finiteDiagonalLaw_injective t
    ((congrArg (fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ)) hlaw).symm.trans hpure)
  simpa only [hηω] using hη

theorem tailConditionalArrayLaw_ae_ovBoundary (M : Draft.Law) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      ∀ᵐ b ∂(tailConditionalArrayLaw M a : Measure Draft.Array), ovBoundary b = ovBoundary a := by
  exact ae_condExpKernel_ae_eq_map (M : Measure Draft.Array) arrayTailSigma
    arrayTailSigma_le_array measurable_ovBoundary_arrayTailSigma

theorem coherent_tailConditionalArrayLaw_eq_pure_ae (t : PositiveTheta)
    (pure : Omega → Law)
    (hc : Classification (.finite t) (dixonAnderson (.finite t)) pure)
    (M : Draft.Law) (hM : Coherent (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array), tailConditionalArrayLaw M a = pure (ovBoundary a) := by
  have hp := finite_classification_pure_ae_ovLimit t pure hc
  filter_upwards [extremal_tailConditionalArrayLaw_ae (.finite t) M hM,
    tailConditionalArrayLaw_ae_ovBoundary M] with a ha hbound
  obtain ⟨ω,hω⟩ := hc.2.2.1 _ ha
  have hlim : ∀ᵐ b ∂(tailConditionalArrayLaw M a : Measure Draft.Array), OVLimit b ω := by
    rw [← hω]
    exact hp ω
  obtain ⟨b,hb,hba⟩ := (hlim.and hbound).exists
  have heq : ω = ovBoundary a := (ovBoundary_eq_of_ovLimit hb).symm.trans hba
  rw [heq] at hω
  exact hω.symm

def recoveredBoundaryLaw (M : Draft.Law) : ProbabilityMeasure Omega :=
  (Measure.map ovBoundary (M : Measure Draft.Array)).toProbabilityMeasure

theorem coherent_mixture_formula_of_finite_classification (t : PositiveTheta)
    (pure : Omega → Law) (hm : PureMeasurable pure)
    (hc : Classification (.finite t) (dixonAnderson (.finite t)) pure)
    (M : Draft.Law) (hM : Coherent (dixonAnderson (.finite t)) M) :
    MixtureFormula pure (recoveredBoundaryLaw M) M := by
  intro E hE
  rw [tailConditionalArrayLaw_mixture_formula M E hE]
  change _ = ∫⁻ ω, (pure ω : Measure Draft.Array) E
    ∂Measure.map ovBoundary (M : Measure Draft.Array)
  rw [lintegral_map (hm E hE) measurable_ovBoundary]
  apply lintegral_congr_ae
  filter_upwards [coherent_tailConditionalArrayLaw_eq_pure_ae t pure hc M hM] with a ha
  rw [ha]

theorem mixtureClassification_of_finite_classification (t : PositiveTheta)
    (pure : Omega → Law) (hm : PureMeasurable pure)
    (hc : Classification (.finite t) (dixonAnderson (.finite t)) pure) :
    MixtureClassification (dixonAnderson (.finite t)) pure (mixtureLaw pure hm) := by
  refine ⟨hm, ?_, ?_, ?_⟩
  · intro ν
    exact ⟨mixtureLaw_coherent pure hm _ (fun ω => (hc.1 ω).1) ν,
      mixtureLaw_formula pure hm ν⟩
  · exact mixture_injective_of_pure pure (mixtureLaw pure hm)
      (finite_classification_pure_ae_ovLimit t pure hc) (mixtureLaw_formula pure hm)
  · intro M hM
    refine ⟨recoveredBoundaryLaw M, ?_⟩
    exact (mixtureLaw_unique pure hm (recoveredBoundaryLaw M) M
      (coherent_mixture_formula_of_finite_classification t pure hm hc M hM)).symm

theorem boundaryRecovery_of_finite_classification (t : PositiveTheta)
    (pure : Omega → Law) (hm : PureMeasurable pure)
    (hc : Classification (.finite t) (dixonAnderson (.finite t)) pure) :
    BoundaryRecovery pure (mixtureLaw pure hm) :=
  boundaryRecovery_of_pure pure (mixtureLaw pure hm)
    (finite_classification_pure_ae_ovLimit t pure hc) (mixtureLaw_formula pure hm)

/-- A complete interface is obtained from precisely the remaining pure
classification and eventwise measurability inputs. This is a function of
explicit proofs, not an assumed global finite boundary interface. -/
def boundaryInterfaceOfClassification (t : PositiveTheta) (pure : Omega → Law)
    (hm : PureMeasurable pure)
    (hc : Classification (.finite t) (dixonAnderson (.finite t)) pure) :
    BoundaryInterface t where
  links := dixonAnderson (.finite t)
  links_spec := dixonAnderson_spec (.finite t)
  pure := pure
  mix := mixtureLaw pure hm
  classification := hc
  mixture := mixtureClassification_of_finite_classification t pure hm hc
  recovery := boundaryRecovery_of_finite_classification t pure hm hc

/-- Uniqueness of the mixture operator uses its eventwise formula; no new
surjectivity or recovery assumption is required. -/
theorem existsUnique_mixture_of_finite_classification (t : PositiveTheta)
    (pure : Omega → Law) (hm : PureMeasurable pure)
    (hc : Classification (.finite t) (dixonAnderson (.finite t)) pure) :
    ∃! mix : ProbabilityMeasure Omega → Law,
      MixtureClassification (dixonAnderson (.finite t)) pure mix := by
  refine ⟨mixtureLaw pure hm, mixtureClassification_of_finite_classification t pure hm hc, ?_⟩
  intro mix hmix
  funext ν
  exact mixtureLaw_unique pure hm ν (mix ν) (hmix.2.1 ν).2

end OrbitalBeta
