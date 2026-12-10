module

public import OrbitalBeta.Boundary.FiniteMixtureReduction
public import OrbitalBeta.Boundary.AbstractBoundary
public import OrbitalBeta.Foundations.DiagonalKernel
public import OrbitalBeta.Foundations.ConditionalKernelIdempotence

/-! Measurability from finite classification, conditional on a standard-Borel
abstract boundary. The latter is an explicit additional hypothesis: no Giry
probability-law standard-Borel instance is assumed globally. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
open scoped Topology ENNReal
namespace OrbitalBeta
open Draft Foundations

lemma arrayBottomLaw_pure_eq_of_finite_classification (t : PositiveTheta) (pure : Omega → Law)
    (hc : Classification (.finite t) (dixonAnderson (.finite t)) pure) (ω : Omega) :
    arrayBottomLaw (pure ω) = (finiteDiagonalLaw t ω).toProbabilityMeasure := by
  apply Subtype.ext
  have h := (hc.2.2.2.2 ω).2.2 0
  change Measure.map (fun a : Draft.Array => (a 0).val 0) (pure ω : Measure Draft.Array) = finiteDiagonalLaw t ω
  convert h using 1
  congr 1
  funext a
  change (a 0).val 0 = ∑ j : Fin 1, (a 0).val j
  rw [Fin.sum_univ_one]

/-- Classification makes the scalar bottom law injective on the actual abstract boundary.
This assertion does not require the additional standard-Borel hypothesis below. -/
theorem arrayBottomLaw_abstractBoundary_injective_of_finite_classification
    (t : PositiveTheta) (pure : Omega → Law)
    (hc : Classification (.finite t) (dixonAnderson (.finite t)) pure) :
    Function.Injective (fun w : AbstractBoundary (.finite t) => arrayBottomLaw w.val) := by
  intro P Q hPQ
  obtain ⟨ω,hω⟩ := hc.2.2.1 P.val P.property
  obtain ⟨η,hη⟩ := hc.2.2.1 Q.val Q.property
  have hdiag : (finiteDiagonalLaw t ω).toProbabilityMeasure =
      (finiteDiagonalLaw t η).toProbabilityMeasure := by
    rw [← arrayBottomLaw_pure_eq_of_finite_classification t pure hc ω,
      ← arrayBottomLaw_pure_eq_of_finite_classification t pure hc η,hω,hη]
    exact hPQ
  have hωη : ω = η := by
    apply finiteDiagonalLaw_injective t
    exact congrArg (fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ)) hdiag
  apply Subtype.ext
  rw [← hω,← hη,hωη]

lemma measurable_arrayBottomLaw_giry : Measurable arrayBottomLaw := by
  apply Measurable.subtype_mk
  exact (Measure.measurable_map (fun a : Draft.Array => (a 0).val 0)
    (measurable_arrayEntry 0 0)).comp measurable_subtype_coe

/-- The additional standard-Borel boundary hypothesis is explicit and remains open in
this module. Countable event codes avoid any weak-topology Borel assertion about laws. -/
theorem pureMeasurable_of_finite_classification_of_standardBorelBoundary
    (t : PositiveTheta) (pure : Omega → Law)
    (hc : Classification (.finite t) (dixonAnderson (.finite t)) pure)
    [StandardBorelSpace (AbstractBoundary (.finite t))] : PureMeasurable pure := by
  obtain ⟨T,hTc,hTpi,hTgen,hTm⟩ := exists_countable_measurable_piSystem ℝ
  let : Countable T := hTc.to_subtype
  let code : AbstractBoundary (.finite t) → T → ℝ≥0∞ :=
    fun w E => (arrayBottomLaw w.val : Measure ℝ) E.val
  have hcode : Measurable code := by
    apply Measurable.of_eval
    intro E
    exact (Measure.measurable_coe (hTm E.val E.property)).comp
      (measurable_subtype_coe.comp (measurable_arrayBottomLaw_giry.comp measurable_subtype_coe))
  have hinj : Function.Injective code := by
    intro P Q hPQ
    apply arrayBottomLaw_abstractBoundary_injective_of_finite_classification t pure hc
    apply Subtype.ext
    change (arrayBottomLaw P.val : Measure ℝ) = (arrayBottomLaw Q.val : Measure ℝ)
    apply ext_of_generate_finite T hTgen hTpi
    · intro E hE
      exact congrFun hPQ ⟨E,hE⟩
    · simp only [measure_univ]
  let lift : Omega → AbstractBoundary (.finite t) := fun ω => ⟨pure ω,hc.1 ω⟩
  have hcomp : Measurable (code ∘ lift) := by
    apply Measurable.of_eval
    intro E
    have heq : (fun ω => code (lift ω) E) = (fun ω => finiteDiagonalLaw t ω E.val) := by
      funext ω
      change (arrayBottomLaw (pure ω) : Measure ℝ) E.val = _
      rw [arrayBottomLaw_pure_eq_of_finite_classification t pure hc ω]
      rfl
    rw [show (fun a => (code ∘ lift) a E) = (fun ω => code (lift ω) E) from rfl,heq]
    exact measurable_finiteDiagonalLaw_eval t E.val (hTm E.val E.property)
  have hlift : Measurable lift := (hcode.measurableEmbedding hinj).measurable_comp_iff.mp hcomp
  have hpure : Measurable pure := measurable_subtype_coe.comp hlift
  intro E hE
  exact (Measure.measurable_coe hE).comp (measurable_subtype_coe.comp hpure)

/-- Conditional wrapper isolating the exact extra measurable-space input.
This is not an inhabitant of the global finite classification. -/
def boundaryInterfaceOfClassificationOfStandardBorelBoundary
    (t : PositiveTheta) (pure : Omega → Law)
    (hc : Classification (.finite t) (dixonAnderson (.finite t)) pure)
    [StandardBorelSpace (AbstractBoundary (.finite t))] : BoundaryInterface t :=
  boundaryInterfaceOfClassification t pure
    (pureMeasurable_of_finite_classification_of_standardBorelBoundary t pure hc) hc

end OrbitalBeta
