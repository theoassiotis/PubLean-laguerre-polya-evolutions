module

public import LaguerreGeneral.Internal.GeneratorPolynomials
public import LaguerreGeneral.Internal.ResidueDensity
public import LaguerreGeneral.Frozen.Probability
import Mathlib.Tactic

public section

open scoped BigOperators
open MeasureTheory Set

namespace LaguerreGeneral.Internal

/-- The literal source measure is concentrated on the strict interlacing box;
endpoint boundary sets have zero base measure, even for singular shape exponents. -/
lemma dixonAndersonMeasureExpr_ae_strictInterlacing (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ) :
    ∀ᵐ y ∂dixonAndersonMeasureExpr n θ x, y ∈ strictInterlacingSet n x := by
  unfold dixonAndersonMeasureExpr
  rw [← Measure.restrict_congr_set (strictInterlacingSet_ae_eq_interlacingRegion n x)]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (isOpen_strictInterlacingSet n x).measurableSet)

lemma strictMono_of_mem_strictInterlacing (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (hy : y ∈ strictInterlacingSet n x) : StrictMono y := by
  intro i j hij
  exact ((hy i).2.trans_le (hx.monotone (Fin.castSucc_lt_iff_succ_le.mp hij))).trans (hy j).1

lemma dixonAndersonMeasureExpr_ae_injective (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) : ∀ᵐ y ∂dixonAndersonMeasureExpr n θ x, Function.Injective y :=
  (dixonAndersonMeasureExpr_ae_strictInterlacing n θ x).mono
    (fun y hy => (strictMono_of_mem_strictInterlacing n x hx y hy).injective)

/-- Both right-hand generator integrands are genuinely integrable for every
symmetric polynomial, including θ=1/2 and signed strict upper nodes. -/
lemma generators_polynomial_integrable (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (d a b : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    Integrable (laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p))
        (dixonAndersonMeasureExpr n θ x) ∧
      Integrable (jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p))
        (dixonAndersonMeasureExpr n θ x) := by
  let := dixonAnderson_probability_of_pos n θ hθ x hx
  obtain ⟨L, J, hrep⟩ := exists_generator_polynomials n d θ a b p hp
  constructor
  · apply (polynomial_integrable_of_finite n θ x L).congr
    exact (dixonAndersonMeasureExpr_ae_injective n θ x hx).mono
      (fun y hy => (hrep y hy).1.symm)
  · apply (polynomial_integrable_of_finite n θ x J).congr
    exact (dixonAndersonMeasureExpr_ae_injective n θ x hx).mono
      (fun y hy => (hrep y hy).2.symm)

end LaguerreGeneral.Internal
