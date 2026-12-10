module

public import OrbitalBeta.Foundations.OVPointConfiguration
public import OrbitalBeta.Boundary.FiniteCoherentOV

/-! One almost-sure O-V event supplies every continuous point test vanishing
near zero for an actual finite-positive coherent array law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace OrbitalBeta
open Draft Foundations

/-- The test-function quantifier is INSIDE the same almost-sure O-V event.
No intersection over a countable or uncountable test family is taken. -/
theorem coherent_finite_ae_ov_and_normalized_point_tests {E : Type*} [NormedAddCommGroup E]
    (t : PositiveTheta) (M : Draft.Law) (hM : Coherent (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array), OVLimit a (ovBoundary a) ∧
      ∀ f : ℝ → E, Continuous f → (∃ ε > 0, ∀ x, |x| < ε → f x = 0) →
        Tendsto (fun n => ∑ j : Fin (n+1), f ((a n).val j / (n+1 : ℕ))) atTop
          (𝓝 ((∑' k, f ((ovBoundary a).alphaPlus k)) +
            ∑' k, f (-(ovBoundary a).alphaMinus k))) := by
  filter_upwards [coherent_finite_ae_ovBoundary t M hM] with a ha
  exact ⟨ha, fun f hf hzero => tendsto_normalized_point_test_of_ovLimit ha f hf hzero⟩

theorem coherent_finite_ae_normalized_point_tests {E : Type*} [NormedAddCommGroup E]
    (t : PositiveTheta) (M : Draft.Law) (hM : Coherent (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      ∀ f : ℝ → E, Continuous f → (∃ ε > 0, ∀ x, |x| < ε → f x = 0) →
        Tendsto (fun n => ∑ j : Fin (n+1), f ((a n).val j / (n+1 : ℕ))) atTop
          (𝓝 ((∑' k, f ((ovBoundary a).alphaPlus k)) +
            ∑' k, f (-(ovBoundary a).alphaMinus k))) :=
  (coherent_finite_ae_ov_and_normalized_point_tests t M hM).mono fun _ ha => ha.2

end OrbitalBeta
