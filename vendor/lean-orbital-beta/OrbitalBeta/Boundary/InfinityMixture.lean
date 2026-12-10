module

public import OrbitalBeta.Boundary.InfinityClassification
public import OrbitalBeta.Boundary.MixtureConstruction



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta
open Draft Foundations

lemma pureInfinity_measurable : PureMeasurable pureInfinity := by
  intro E hE
  change Measurable (fun ω => Measure.dirac (infinityArray ω) E)
  exact (Measure.measurable_coe hE).comp
    (Measure.measurable_dirac.comp measurable_infinityArray)

def mixInfinity (ν : ProbabilityMeasure Omega) : Law :=
  mixtureLaw pureInfinity pureInfinity_measurable ν

lemma mixInfinity_coherent (ν : ProbabilityMeasure Omega) :
    Coherent (dixonAnderson .infinity) (mixInfinity ν) :=
  mixtureLaw_coherent pureInfinity pureInfinity_measurable (dixonAnderson .infinity)
    pureInfinity_coherent ν

lemma mixInfinity_formula (ν : ProbabilityMeasure Omega) :
    MixtureFormula pureInfinity ν (mixInfinity ν) :=
  mixtureLaw_formula pureInfinity pureInfinity_measurable ν

/-- The same supplied mixing law is recovered by the common O-V map. -/
theorem infinityBoundaryLaw_mixInfinity (ν : ProbabilityMeasure Omega) :
    infinityBoundaryLaw (mixInfinity ν) = ν := by
  apply Subtype.ext
  exact mixture_boundary_pushforward pureInfinity pureInfinity_ae_ovLimit ν
    (mixInfinity ν) (mixInfinity_formula ν)

lemma mixInfinity_injective : Function.Injective mixInfinity := by
  intro ν η h
  simpa only [infinityBoundaryLaw_mixInfinity] using congrArg infinityBoundaryLaw h

lemma mixInfinity_surjective_coherent (M : Law) (hM : Coherent (dixonAnderson .infinity) M) :
    ∃ ν, mixInfinity ν = M := by
  refine ⟨infinityBoundaryLaw M, ?_⟩
  apply infinityBoundaryLaw_injective (mixInfinity_coherent _) hM
  exact infinityBoundaryLaw_mixInfinity _

theorem mixtureClassification_infinity :
    MixtureClassification (dixonAnderson .infinity) pureInfinity mixInfinity :=
  ⟨pureInfinity_measurable, fun ν => ⟨mixInfinity_coherent ν, mixInfinity_formula ν⟩,
    mixInfinity_injective, mixInfinity_surjective_coherent⟩

theorem boundaryRecovery_infinity : BoundaryRecovery pureInfinity mixInfinity :=
  boundaryRecovery_of_pure pureInfinity mixInfinity pureInfinity_ae_ovLimit mixInfinity_formula

lemma mixInfinity_unique (mix : ProbabilityMeasure Omega → Law)
    (h : MixtureClassification (dixonAnderson .infinity) pureInfinity mix) :
    mix = mixInfinity := by
  funext ν
  exact mixtureLaw_unique pureInfinity pureInfinity_measurable ν (mix ν) (h.2.1 ν).2

 
theorem theorem116_infinity :
    ∃ (K : Links) (pure : Omega → Law),
      IsDixonAnderson .infinity K ∧ Classification .infinity K pure ∧
        ∃! mix : ProbabilityMeasure Omega → Law, MixtureClassification K pure mix :=
  ⟨dixonAnderson .infinity, pureInfinity, dixonAnderson_spec .infinity,
    classification_infinity, mixInfinity, mixtureClassification_infinity, mixInfinity_unique⟩

 
theorem theorem36_infinity :
    ∃ (K : Links) (pure : Omega → Law) (mix : ProbabilityMeasure Omega → Law),
      IsDixonAnderson .infinity K ∧ Classification .infinity K pure ∧
        MixtureClassification K pure mix ∧ BoundaryRecovery pure mix :=
  ⟨dixonAnderson .infinity, pureInfinity, mixInfinity, dixonAnderson_spec .infinity,
    classification_infinity, mixtureClassification_infinity, boundaryRecovery_infinity⟩

end OrbitalBeta
