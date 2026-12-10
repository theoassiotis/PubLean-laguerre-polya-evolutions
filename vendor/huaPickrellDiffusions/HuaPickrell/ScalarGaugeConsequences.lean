module

public import HuaPickrell.ScalarGaugeLaw
public import HuaPickrell.ScalarGaugeIntertwining
public import HuaPickrell.ScalarComposition
public import HuaPickrell.KilledProductLaw
import Mathlib.Tactic

/-! The affine density discharges the scalar inputs and gives the strict
Karlin–McGregor and Vandermonde semigroups. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace HuaPickrell.ScalarGauge

universe u

/-- The complete scalar analytic package for the source proof of Theorem 5.1. -/
theorem scalarAnalyticInput : ScalarAnalyticInput.{u} :=
  scalarAnalyticInput_of_affineGauge isScalarDiffusion_affine

/-- Chapman–Kolmogorov holds pointwise for the same actual affine density. -/
theorem affine_density_composition (c d : ℝ) : ScalarDensityComposition (density c d) :=
  scalarDensityComposition_of_uniform_bound (isScalarDiffusion_affine.{0} c d)
    (fun t ht => ⟨_, densityEnvelopeConstant_nonneg c d t, density_uniform_bound c d ht⟩)

/-- The exact killed determinant for the product of any affine scalar diffusion. -/
theorem killed_affine_terminalLaw {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (D : BrownianBasis n Ω μ)
    (c d : ℝ) (x : Fin n → ℝ) (hx : StrictMono x) (Z : Time → Ω → Fin n → ℝ)
    (hZ : ProductScalar.IsProductSolution D c d x Z) {t : Time} (ht : 0 < t) :
    (∀ y, StrictMono y → 0 ≤ InterlacingDiffusions.determinantKernel (density c d t) x y) ∧
      KilledProductLaw.killedTerminalLaw (μ := μ) Z t =
        (volume.restrict {y | StrictMono y}).withDensity
          (fun y => ENNReal.ofReal (InterlacingDiffusions.determinantKernel (density c d t) x y)) := by
  let p := fun i : Fin n => density c d t (x i)
  have hpC (i : Fin n) : Continuous (p i) := by
    change Continuous ((fun q : ℝ × ℝ => density c d t q.1 q.2) ∘ (fun y : ℝ => (x i, y)))
    exact Continuous.comp (continuous_density c d t)
      (continuous_const.prodMk continuous_id : Continuous fun y : ℝ => (x i, y))
  exact KilledProductLaw.killedTerminalLaw_eq_withDensity D c d x hx Z hZ t p
    (fun i => integrable_density c d ht (x i)) hpC
    (fun i y => (density_pos c d ht (x i) y).le)
    (fun i => affine_kernel_eq_density c d t ht (x i))

theorem karlinMcGregor_nonneg (c d : ℝ) {n : ℕ} {t : Time} (ht : 0 < t)
    (x y : Interior n) : 0 ≤ InterlacingDiffusions.determinantKernel (density c d t) x.val y.val := by
  let D := EndpointSemigroup.referenceBasis n
  obtain ⟨Z, hZ⟩ := ProductScalar.exists_productSolution D c d x.val
  exact (killed_affine_terminalLaw D c d x.val x.property Z hZ ht).1 y.val y.property

theorem primal_polynomial_moments (s : ℂ) (n : ℕ) :
    ScalarPolynomialMoments s n (primalDensity s n) :=
  ScalarMoments.scalarPolynomialMoments_of_isScalarDiffusion
    (EndpointSemigroup.referenceBasis 1) s n _ _ (isScalarDiffusion_primal s n)

/-- The unconditional analytic strict-chamber Doob semigroup at finite level. -/
noncomputable def primalInteriorSemigroup (s : ℂ) (n : ℕ) : MarkovSemigroup (Interior n) :=
  hpInteriorSemigroup s (primalDensity s n) n (primal_polynomial_moments s n)
    (fun t _ => continuous_density (primalSlope s n) (primalIntercept s) t)
    (fun _ ht => karlinMcGregor_nonneg (primalSlope s n) (primalIntercept s) ht)
    (affine_density_composition (primalSlope s n) (primalIntercept s))

theorem primalInteriorSemigroup_density (s : ℂ) {n : ℕ} {t : Time} (ht : 0 < t)
    (x : Interior n) :
    (primalInteriorSemigroup s n).kernel t x =
      (InterlacingDiffusions.chamberVolume n).withDensity
        (fun y => ENNReal.ofReal (hpDensity s (primalDensity s n) t
          (Interior.toChamber x) (Interior.toChamber y))) :=
  hpInteriorSemigroup_density _ _ _ _ ht x

/-- The remaining finite prerequisite for the source intertwining is the finite
Feller statement. The scalar, adjacent-link and determinant-integration inputs are proved. -/
theorem theorem51_of_finiteFeller (h : Lemma43.{u}) : Theorem51.{u} :=
  theorem51_of_scalarAnalyticInput_and_feller scalarAnalyticInput h

end HuaPickrell.ScalarGauge
