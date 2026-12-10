module

public import OrbitalBeta.Boundary.InfinityRecovery
public import OrbitalBeta.Foundations.InfinityUniqueness

/-! The measurable infinity boundary map is injective on consistent arrays,
and its pushforward is injective on actual coherent probability laws.
Surjectivity onto all of Omega is a separate construction obligation. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta
open Draft Foundations

lemma isClosed_derivativeConsistent : IsClosed {a : Array | DerivativeConsistent a} := by
  simp only [DerivativeConsistent, Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_eq (continuous_apply n)
    ((continuous_derivativeRow (n+1)).comp (continuous_apply (n+1)))

abbrev DerivativeArray := {a : Array // DerivativeConsistent a}

instance : PolishSpace DerivativeArray := isClosed_derivativeConsistent.polishSpace

def infinityParameter (a : DerivativeArray) : Omega := ovBoundary a.val

lemma measurable_infinityParameter : Measurable infinityParameter :=
  measurable_ovBoundary.comp measurable_subtype_coe

lemma infinityParameter_injective : Function.Injective infinityParameter := by
  intro a b hab
  have ha : OVLimit a.val (ovBoundary a.val) := (hasOVLimit_iff_boundary a.val).mp
    (hasOVLimit_of_derivative_consistent a.val a.property)
  have hb : OVLimit b.val (ovBoundary b.val) := (hasOVLimit_iff_boundary b.val).mp
    (hasOVLimit_of_derivative_consistent b.val b.property)
  apply Subtype.ext
  apply derivative_consistent_array_eq_of_ovLimit a.val b.val a.property b.property ha
  change ovBoundary a.val = ovBoundary b.val at hab
  simpa only [hab] using hb

lemma measurableEmbedding_infinityParameter : MeasurableEmbedding infinityParameter :=
  measurable_infinityParameter.measurableEmbedding infinityParameter_injective

lemma measurableSet_range_infinityParameter : MeasurableSet (Set.range infinityParameter) :=
  measurableEmbedding_infinityParameter.measurableSet_range

def consistentArrayLaw (M : Law) (hM : Coherent (dixonAnderson .infinity) M) :
    ProbabilityMeasure DerivativeArray :=
  ⟨Measure.comap Subtype.val (M : Measure Array), by
    apply (MeasurableEmbedding.subtype_coe measurableSet_derivativeConsistent).isProbabilityMeasure_comap
    filter_upwards [ae_derivativeConsistent_of_coherent hM] with a ha
    exact ⟨⟨a,ha⟩,rfl⟩⟩

lemma consistentArrayLaw_map (M : Law) (hM : Coherent (dixonAnderson .infinity) M) :
    Measure.map Subtype.val (consistentArrayLaw M hM : Measure DerivativeArray) =
      (M : Measure Array) := by
  change Measure.map Subtype.val (Measure.comap Subtype.val (M : Measure Array)) = _
  exact (map_comap_subtype_coe (μ := (M : Measure Array)) measurableSet_derivativeConsistent).trans
    (Measure.restrict_eq_self_of_ae_mem (ae_derivativeConsistent_of_coherent hM))

lemma consistentArrayLaw_parameter_map (M : Law) (hM : Coherent (dixonAnderson .infinity) M) :
    Measure.map infinityParameter (consistentArrayLaw M hM : Measure DerivativeArray) =
      (infinityBoundaryLaw M : Measure Omega) := by
  rw [infinityBoundaryLaw_coe, ← consistentArrayLaw_map M hM,
    Measure.map_map measurable_ovBoundary measurable_subtype_coe]
  rfl

theorem infinityBoundaryLaw_injective {M P : Law}
    (hM : Coherent (dixonAnderson .infinity) M)
    (hP : Coherent (dixonAnderson .infinity) P)
    (h : infinityBoundaryLaw M = infinityBoundaryLaw P) : M = P := by
  have hs : (consistentArrayLaw M hM : Measure DerivativeArray) =
      (consistentArrayLaw P hP : Measure DerivativeArray) := by
    apply measurableEmbedding_infinityParameter.map_injective
    rw [consistentArrayLaw_parameter_map, consistentArrayLaw_parameter_map, h]
  apply Subtype.ext
  exact (consistentArrayLaw_map M hM).symm.trans
    ((congrArg (Measure.map (Subtype.val : DerivativeArray → Array)) hs).trans
      (consistentArrayLaw_map P hP))

end OrbitalBeta
