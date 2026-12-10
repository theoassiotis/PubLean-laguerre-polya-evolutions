module

public import OrbitalBeta.Boundary.InfinityCoherence
public import OrbitalBeta.Boundary.OV
public import OrbitalBeta.Foundations.InfinityOV

/-! Almost-sure O-V existence and measurable boundary recovery for the
actual deterministic infinity system. This does not construct every pure omega law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta
open Draft Foundations

/-- Every coherent law for the actual infinity links has an O-V limit a.s. -/
theorem coherent_infinity_ae_hasOVLimit {M : Law}
    (hM : Coherent (dixonAnderson .infinity) M) :
    ∀ᵐ a ∂(M : Measure Array), HasOVLimit a := by
  filter_upwards [ae_derivativeConsistent_of_coherent hM] with a ha
  exact hasOVLimit_of_derivative_consistent a ha

/-- The common boundary extractor recovers that limit for every coherent law. -/
theorem coherent_infinity_ae_ovBoundary {M : Law}
    (hM : Coherent (dixonAnderson .infinity) M) :
    ∀ᵐ a ∂(M : Measure Array), OVLimit a (ovBoundary a) := by
  filter_upwards [coherent_infinity_ae_hasOVLimit hM] with a ha
  exact (hasOVLimit_iff_boundary a).mp ha

/-- The actual boundary distribution, defined for any array probability law. -/
def infinityBoundaryLaw (M : Law) : ProbabilityMeasure Omega :=
  M.map ovBoundary

@[simp] theorem infinityBoundaryLaw_coe (M : Law) :
    (infinityBoundaryLaw M : Measure Omega) = Measure.map ovBoundary (M : Measure Array) := rfl

/-- Infinity analogue of the general a.s. export: the boundary law is an
actual pushforward, without any decomposition-surjectivity premise. -/
theorem almostSureOV_infinity (M : Law) (hM : Coherent (dixonAnderson .infinity) M) :
    ∃ (ν : ProbabilityMeasure Omega) (boundary : Array → Omega),
      Measurable boundary ∧ Measure.map boundary (M : Measure Array) = (ν : Measure Omega) ∧
      (∀ᵐ a ∂(M : Measure Array), OVLimit a (boundary a)) :=
  ⟨infinityBoundaryLaw M, ovBoundary, measurable_ovBoundary, rfl,
    coherent_infinity_ae_ovBoundary hM⟩

theorem extremal_infinity_has_unique_ov_parameter {M : Law}
    (hM : Extremal (dixonAnderson .infinity) M) :
    ∃ a : Array, (M : Measure Array) = Measure.dirac a ∧
      DerivativeConsistent a ∧ ∃! ω : Omega, OVLimit a ω := by
  obtain ⟨a, ha, hc⟩ := exists_dirac_of_extremal_infinity hM
  obtain ⟨ω,hω⟩ := hasOVLimit_of_derivative_consistent a hc
  exact ⟨a,ha,hc,ω,hω,fun _ h => ovLimit_unique h hω⟩

end OrbitalBeta
