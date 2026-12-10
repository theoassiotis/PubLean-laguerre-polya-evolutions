module

public import OrbitalBeta.Boundary.InfinityBoundaryMap
public import OrbitalBeta.Boundary.InfinityDiagonal
public import OrbitalBeta.Foundations.InfinityExistence



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta
open Draft Foundations

lemma infinityParameter_surjective : Function.Surjective infinityParameter := by
  intro ω
  obtain ⟨a,ha,hω⟩ := exists_derivative_consistent_ovLimit ω
  exact ⟨⟨a,ha⟩, ovBoundary_eq_of_ovLimit hω⟩

instance : Nonempty DerivativeArray := by
  obtain ⟨a,ha,_⟩ := exists_derivative_consistent_ovLimit omegaZero
  exact ⟨⟨a,ha⟩⟩

/-- The measurable inverse is used only after proving surjectivity. -/
def infinityArray (ω : Omega) : Draft.Array :=
  (measurableEmbedding_infinityParameter.invFun ω).val

lemma measurable_infinityArray : Measurable infinityArray :=
  measurable_subtype_coe.comp measurableEmbedding_infinityParameter.measurable_invFun

lemma infinityArray_consistent (ω : Omega) : DerivativeConsistent (infinityArray ω) :=
  (measurableEmbedding_infinityParameter.invFun ω).property

@[simp] lemma infinityArray_boundary (ω : Omega) : ovBoundary (infinityArray ω) = ω := by
  obtain ⟨a,rfl⟩ := infinityParameter_surjective ω
  exact congrArg infinityParameter
    (measurableEmbedding_infinityParameter.leftInverse_invFun a)

@[simp] lemma infinityArray_of_consistent (a : Draft.Array) (ha : DerivativeConsistent a) :
    infinityArray (ovBoundary a) = a :=
  congrArg Subtype.val
    (measurableEmbedding_infinityParameter.leftInverse_invFun (⟨a,ha⟩ : DerivativeArray))

lemma infinityArray_ovLimit (ω : Omega) : OVLimit (infinityArray ω) ω := by
  have h := (hasOVLimit_iff_boundary (infinityArray ω)).mp
    (hasOVLimit_of_derivative_consistent (infinityArray ω) (infinityArray_consistent ω))
  simpa only [infinityArray_boundary] using h

lemma infinityArray_injective : Function.Injective infinityArray := by
  intro ω η h
  simpa only [infinityArray_boundary] using congrArg ovBoundary h

def pureInfinity (ω : Omega) : Law := (Measure.dirac (infinityArray ω)).toProbabilityMeasure

@[simp] lemma pureInfinity_coe (ω : Omega) :
    (pureInfinity ω : Measure Array) = Measure.dirac (infinityArray ω) := rfl

lemma pureInfinity_extremal (ω : Omega) : Extremal (dixonAnderson .infinity) (pureInfinity ω) :=
  (extremal_infinity_dirac_iff (infinityArray ω)).mpr (infinityArray_consistent ω)

lemma pureInfinity_coherent (ω : Omega) : Coherent (dixonAnderson .infinity) (pureInfinity ω) :=
  (pureInfinity_extremal ω).1

lemma pureInfinity_injective : Function.Injective pureInfinity := by
  intro ω η h
  apply infinityArray_injective
  apply injective_dirac
  exact congrArg (fun M : Law => (M : Measure Array)) h

lemma pureInfinity_surjective_extremal (M : Law) (hM : Extremal (dixonAnderson .infinity) M) :
    ∃ ω, pureInfinity ω = M := by
  obtain ⟨a,ha,hc⟩ := exists_dirac_of_extremal_infinity hM
  refine ⟨ovBoundary a, ?_⟩
  apply Subtype.ext
  change Measure.dirac (infinityArray (ovBoundary a)) = (M : Measure Array)
  rw [infinityArray_of_consistent a hc]
  exact ha.symm

lemma pureInfinity_ae_ovLimit (ω : Omega) :
    ∀ᵐ a ∂(pureInfinity ω : Measure Array), OVLimit a ω := by
  rw [pureInfinity_coe]
  filter_upwards [ae_eq_dirac (id : Array → Array)] with a ha
  change a = infinityArray ω at ha
  rw [ha]
  exact infinityArray_ovLimit ω

lemma pureInfinity_deterministicBoundary (ω : Omega) : DeterministicBoundary ω (pureInfinity ω) :=
  deterministicBoundary_of_derivative_consistent (infinityArray ω)
    (infinityArray_consistent ω) (infinityArray_ovLimit ω)

lemma pureInfinity_iidDiagonal (ω : Omega) : IIDDiagonal .infinity ω (pureInfinity ω) :=
  iidDiagonal_infinity_of_derivative_consistent (infinityArray ω)
    (infinityArray_consistent ω) (infinityArray_ovLimit ω)



theorem classification_infinity : Classification .infinity (dixonAnderson .infinity) pureInfinity :=
  ⟨pureInfinity_extremal, pureInfinity_injective, pureInfinity_surjective_extremal,
    pureInfinity_iidDiagonal, pureInfinity_deterministicBoundary⟩

theorem theorem113_infinity :
    (∃! K : Links, IsDixonAnderson .infinity K) ∧
      ∃ (K : Links) (pure : Omega → Law),
        IsDixonAnderson .infinity K ∧ Classification .infinity K pure :=
  ⟨existsUnique_dixonAnderson .infinity, dixonAnderson .infinity, pureInfinity,
    dixonAnderson_spec .infinity, classification_infinity⟩

end OrbitalBeta
