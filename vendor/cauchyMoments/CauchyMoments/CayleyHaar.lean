module
public import CauchyMoments.CayleyHaarInvariance
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Genuine normalized Haar identification

The actual base Cayley probability law is left invariant, finite on compact
sets and positive on open sets by regularity. Thus it is Haar, and normalized
Haar uniqueness identifies its actual pushforward with every Haar probability
measure. The actual Cayley chart is open and its complement is Haar-null.
The final nonnegative integral transport retains the literal endpoint
determinant density and its printed normalizer.
-/

public section
noncomputable section
open Matrix MeasureTheory TopologicalSpace
open scoped ENNReal
namespace CauchyMoments

instance unitaryGroup_secondCountableTopology (N : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin N) ℂ) := by
  let : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  exact Subtype.secondCountableTopology (unitary (Matrix (Fin N) (Fin N) ℂ) : Set (Matrix (Fin N) (Fin N) ℂ))

instance unitaryGroup_locallyCompactSpace (N : ℕ) :
    LocallyCompactSpace (Matrix.unitaryGroup (Fin N) ℂ) := by
  let : LocallyCompactSpace (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → ℂ))
  exact (isClosed_unitary (R := Matrix (Fin N) (Fin N) ℂ)).locallyCompactSpace

instance unitaryGroup_pseudoMetrizableSpace (N : ℕ) :
    PseudoMetrizableSpace (Matrix.unitaryGroup (Fin N) ℂ) := by
  let : PseudoMetrizableSpace (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin N → Fin N → ℂ))
  infer_instance

/-- The literal s=0 Hermitian determinant law pushes forward to an actual
Haar probability measure on the full unitary group. -/
instance cayleyBaseMeasure_isHaarMeasure (N : ℕ) : Measure.IsHaarMeasure (cayleyBaseMeasure N) where
  toIsFiniteMeasureOnCompacts := inferInstance
  toIsMulLeftInvariant := inferInstance
  toIsOpenPosMeasure := inferInstance

/-- Identification with every normalized Haar measure; no choice of Haar
normalizer or renamed pushforward law is assumed. -/
theorem cayleyBaseMeasure_eq_haarProbability (N : ℕ) (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ))
    [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] : cayleyBaseMeasure N=ν :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure (cayleyBaseMeasure N) ν

/-- The actual source Cayley map transports the literal endpoint matrix law
to any normalized Haar measure. -/
theorem measurePreserving_hermitianCayley_haar (N : ℕ)
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ))
    [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    MeasurePreserving hermitianCayley (hermitianCauchyBaseMeasure N) ν :=
  ⟨(continuous_hermitianCayley N).measurable,cayleyBaseMeasure_eq_haarProbability N ν⟩

theorem isOpen_cayleyUnitaryChart (N : ℕ) :
    IsOpen {U : Matrix.unitaryGroup (Fin N) ℂ | IsUnit (1+(U:Matrix (Fin N) (Fin N) ℂ))} := by
  have he : {U : Matrix.unitaryGroup (Fin N) ℂ | IsUnit (1+(U:Matrix (Fin N) (Fin N) ℂ))}=
      {U : Matrix.unitaryGroup (Fin N) ℂ | Matrix.det (1+(U:Matrix (Fin N) (Fin N) ℂ))≠0} := by
    ext U
    simp only [Set.mem_ofPred_eq,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  rw [he]
  exact (isOpen_ne_fun (continuous_const.add continuous_subtype_val).matrix_det continuous_const)

theorem ae_cayleyBaseMeasure_chart (N : ℕ) :
    ∀ᵐ (U : Matrix.unitaryGroup (Fin N) ℂ) ∂cayleyBaseMeasure N,IsUnit (1+(U:Matrix (Fin N) (Fin N) ℂ)) := by
  rw [cayleyBaseMeasure]
  apply (ae_map_iff (continuous_hermitianCayley N).measurable.aemeasurable
    (isOpen_cayleyUnitaryChart N).measurableSet).mpr
  exact Filter.Eventually.of_forall isUnit_one_add_hermitianCayley

/-- The Cayley chart complement is null for actual Haar probability. -/
theorem ae_haarProbability_cayleyChart (N : ℕ) (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ))
    [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν] :
    ∀ᵐ (U : Matrix.unitaryGroup (Fin N) ℂ) ∂ν,IsUnit (1+(U:Matrix (Fin N) (Fin N) ℂ)) := by
  rw [←cayleyBaseMeasure_eq_haarProbability N ν]
  exact ae_cayleyBaseMeasure_chart N

theorem lintegral_haarProbability_cayley (N : ℕ) (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ))
    [Measure.IsHaarMeasure ν] [IsProbabilityMeasure ν]
    (g : Matrix.unitaryGroup (Fin N) ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ U,g U ∂ν)=
      ∫⁻ H,ENNReal.ofReal (hermitianCauchyBaseDensity N H)*g (hermitianCayley H)
        ∂hermitianEntryMeasure N := by
  rw [←cayleyBaseMeasure_eq_haarProbability N ν]
  exact lintegral_cayleyBaseMeasure g hg

end CauchyMoments
end
