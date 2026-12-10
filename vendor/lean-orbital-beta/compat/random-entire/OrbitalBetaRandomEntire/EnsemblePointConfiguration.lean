module

public import OrbitalBeta.Boundary.CoherentPointConfiguration
public import OrbitalBetaRandomEntire.EnsembleApplicationAdapter

/-! Native normalized point tests for the actual coherent HP/IL ensembles,
using their SAME recovered native parameters as the analytic entire-function
limit. All native parameter domains retain the pinned density convention. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace OrbitalBetaRandomEntire
open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations OV.Ensembles

/-- Exact native rank-`N` test convergence. The `N=0` term is the empty sum;
the checked nonempty-row theorem is transferred by an atTop index shift. -/
theorem tendsto_native_point_test_of_conditions {E : Type*} [NormedAddCommGroup E]
    {a : OV.InterlacingArray} {p : OV.Parameters}
    (ha : OV.Conditions a.normalizedRows p)
    (f : ℝ → E) (hf : Continuous f)
    (hzero : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) :
    Tendsto (fun N => ∑ j : Fin N, f ((a.row N).x j / (N : ℝ))) atTop
      (𝓝 ((∑' k, f (p.pos k)) + ∑' k, f (-p.neg k))) := by
  have hOV : OVLimit (forgetArray a) (ofParameters p) := by
    apply (conditions_normalizedRows_iff a (ofParameters p)).mp
    simpa only [toParameters_ofParameters] using ha
  have h := tendsto_normalized_point_test_of_ovLimit hOV f hf hzero
  change Tendsto (fun n => ∑ j : Fin (n+1), f ((a.row (n+1)).x j / ((n+1 : ℕ) : ℝ)))
    atTop (𝓝 ((∑' k, f (p.pos k)) + ∑' k, f (-p.neg k))) at h
  exact (tendsto_add_atTop_iff_nat 1).mp h

/-- One native probability-one Conditions event implies every test limit
simultaneously, with its original measurable recovered boundary function. -/
theorem native_coherent_ae_conditions_and_point_tests {E : Type*} [NormedAddCommGroup E]
    (t : PositiveTheta) (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M) :
    ∀ᵐ a ∂(M : Measure OV.InterlacingArray),
      OV.Conditions a.normalizedRows (nativeArrayBoundary a) ∧
        ∀ f : ℝ → E, Continuous f → (∃ ε > 0, ∀ x, |x| < ε → f x = 0) →
          Tendsto (fun N => ∑ j : Fin N, f ((a.row N).x j / (N : ℝ))) atTop
            (𝓝 ((∑' k, f ((nativeArrayBoundary a).pos k)) +
              ∑' k, f (-(nativeArrayBoundary a).neg k))) := by
  filter_upwards [native_coherent_ae_conditions t M hM] with a ha
  exact ⟨ha, fun f hf hzero => tendsto_native_point_test_of_conditions ha f hf hzero⟩

theorem native_coherent_ae_normalized_point_tests {E : Type*} [NormedAddCommGroup E]
    (t : PositiveTheta) (M : ProbabilityMeasure OV.InterlacingArray)
    (hM : OV.Orbital.CoherentArrayLaw t.val t.property M) :
    ∀ᵐ a ∂(M : Measure OV.InterlacingArray),
      ∀ f : ℝ → E, Continuous f → (∃ ε > 0, ∀ x, |x| < ε → f x = 0) →
        Tendsto (fun N => ∑ j : Fin N, f ((a.row N).x j / (N : ℝ))) atTop
          (𝓝 ((∑' k, f ((nativeArrayBoundary a).pos k)) +
            ∑' k, f (-(nativeArrayBoundary a).neg k))) :=
  (native_coherent_ae_conditions_and_point_tests t M hM).mono fun _ ha => ha.2

/-- Actual native HP ensemble: beta>0 and the unchanged native HPParameter
domain, with every test inside one almost-sure event. -/
theorem nativeHuaPickrell_ae_normalized_point_tests {E : Type*} [NormedAddCommGroup E]
    (β : ℝ) (hβ : 0 < β) (s : HPParameter) :
    ∀ᵐ a ∂(nativeHuaPickrellArrayLaw β hβ s : Measure OV.InterlacingArray),
      ∀ f : ℝ → E, Continuous f → (∃ ε > 0, ∀ x, |x| < ε → f x = 0) →
        Tendsto (fun N => ∑ j : Fin N, f ((a.row N).x j / (N : ℝ))) atTop
          (𝓝 ((∑' k, f ((nativeArrayBoundary a).pos k)) +
            ∑' k, f (-(nativeArrayBoundary a).neg k))) :=
  native_coherent_ae_normalized_point_tests (ensembleTheta β hβ) _
    (nativeHuaPickrellArrayLaw_coherent β hβ s)

/-- Actual native inverse-Laguerre ensemble: beta>0 and the unchanged
native ILParameter domain and density scale. -/
theorem nativeInverseLaguerre_ae_normalized_point_tests {E : Type*} [NormedAddCommGroup E]
    (β : ℝ) (hβ : 0 < β) (η : ILParameter) :
    ∀ᵐ a ∂(nativeInverseLaguerreArrayLaw β hβ η : Measure OV.InterlacingArray),
      ∀ f : ℝ → E, Continuous f → (∃ ε > 0, ∀ x, |x| < ε → f x = 0) →
        Tendsto (fun N => ∑ j : Fin N, f ((a.row N).x j / (N : ℝ))) atTop
          (𝓝 ((∑' k, f ((nativeArrayBoundary a).pos k)) +
            ∑' k, f (-(nativeArrayBoundary a).neg k))) :=
  native_coherent_ae_normalized_point_tests (ensembleTheta β hβ) _
    (nativeInverseLaguerreArrayLaw_coherent β hβ η)

end OrbitalBetaRandomEntire
