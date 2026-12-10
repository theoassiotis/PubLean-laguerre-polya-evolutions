module

public import OrbitalBeta.Boundary.ExtremalOrbitalLimit
public import OrbitalBeta.Foundations.TraceLawSubsequences
public import OrbitalBeta.Foundations.WeakLawTightness

/-! Exact actual-law consumer for the full almost-sure orbital approximation. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta.Audit
open Draft Foundations

example (θ : Theta) (M : Law) (hM : Extremal (OrbitalBeta.dixonAnderson θ) M) :
    ∀ᵐ a ∂(M : Measure Array), ∀ k : ℕ,
      Tendsto (fun n => OrbitalBeta.orbitalPrefixLaw θ k n a) atTop
        (𝓝 (OrbitalBeta.arrayPrefixLaw M k)) :=
  OrbitalBeta.extremal_orbitalPrefixLaw_ae_tendsto θ M hM

#print axioms OrbitalBeta.extremal_orbitalPrefixLaw_ae_tendsto
#print axioms orbitalPrefixHomeomorphRows
#print axioms condExp_exists_tail_measurable_ae_limit
#print axioms OrbitalBeta.extremal_condExp_tail_ae_tendsto
#print axioms ae_tendsto_probabilityMeasure_of_forall_integral_separable
#print axioms tendsto_weightedTraceLaw_of_rowBoundary_subsequence
#print axioms uniform_abs_tails_of_probabilityMeasure_tendsto

end OrbitalBeta.Audit
