module

public import OrbitalBeta.Boundary.CoherentPointConfiguration
public import OrbitalBeta.Foundations.OVPointMeasure

/-! One actual a.s. O-V event carries every test simultaneously; the test
quantifier stays inside the a.s. event, with no new classification input. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace OrbitalBeta.Audit.PointConfiguration
open Draft Foundations
example {E : Type*} [NormedAddCommGroup E] (t : PositiveTheta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array), OVLimit a (ovBoundary a) ∧
      ∀ f : ℝ → E, Continuous f → (∃ ε > 0, ∀ x, |x| < ε → f x = 0) →
        Tendsto (fun n => ∑ j : Fin (n+1), f ((a n).val j / (n+1 : ℕ))) atTop
          (𝓝 ((∑' k, f ((ovBoundary a).alphaPlus k)) +
            ∑' k, f (-(ovBoundary a).alphaMinus k))) :=
  coherent_finite_ae_ov_and_normalized_point_tests t M hM

example {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) :
    TendstoPointMeasuresVaguely (rowPointMeasure a) (boundaryPointMeasure ω) :=
  tendsto_rowPointMeasure_of_ovLimit hω

#print axioms OrbitalBeta.Foundations.exists_uniform_small_ordered_tail
#print axioms OrbitalBeta.Foundations.exists_test_tail_zero_of_tendsto_zero
#print axioms OrbitalBeta.Foundations.summable_test_of_tendsto_zero
#print axioms OrbitalBeta.Foundations.tendsto_sum_range_test_away_zero
#print axioms OrbitalBeta.Foundations.sum_normalized_test_eq_alphaAt
#print axioms OrbitalBeta.Foundations.boundary_point_test_tail_zero
#print axioms OrbitalBeta.Foundations.summable_boundary_point_tests
#print axioms OrbitalBeta.Foundations.tendsto_normalized_point_test_of_ovLimit
#print axioms OrbitalBeta.coherent_finite_ae_ov_and_normalized_point_tests
#print axioms OrbitalBeta.coherent_finite_ae_normalized_point_tests

#print axioms OrbitalBeta.Foundations.nonzeroPointAtom
#print axioms OrbitalBeta.Foundations.rowPointMeasure
#print axioms OrbitalBeta.Foundations.sequencePointMeasure
#print axioms OrbitalBeta.Foundations.boundaryPointMeasure
#print axioms OrbitalBeta.Foundations.compact_punctured_away_zero
#print axioms OrbitalBeta.Foundations.nonzeroPointAtom_apply_eq_zero
#print axioms OrbitalBeta.Foundations.sequencePointMeasure_finiteOnCompacts
#print axioms OrbitalBeta.Foundations.puncturedTestExtension
#print axioms OrbitalBeta.Foundations.puncturedTestExtension_coe
#print axioms OrbitalBeta.Foundations.puncturedTestExtension_zero
#print axioms OrbitalBeta.Foundations.continuous_puncturedTestExtension
#print axioms OrbitalBeta.Foundations.puncturedTestExtension_away_zero
#print axioms OrbitalBeta.Foundations.integral_nonzeroPointAtom
#print axioms OrbitalBeta.Foundations.integral_rowPointMeasure
#print axioms OrbitalBeta.Foundations.integral_sequencePointMeasure
#print axioms OrbitalBeta.Foundations.integral_boundaryPointMeasure
#print axioms OrbitalBeta.Foundations.TendstoPointMeasuresVaguely
#print axioms OrbitalBeta.Foundations.tendsto_rowPointMeasure_of_ovLimit

end OrbitalBeta.Audit.PointConfiguration
