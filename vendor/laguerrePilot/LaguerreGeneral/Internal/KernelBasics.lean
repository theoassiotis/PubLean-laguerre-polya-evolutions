module

public import LaguerreGeneral.Definitions
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

public section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace LaguerreGeneral.Internal

/-- The interlacing set is a product of its n closed adjacent intervals. -/
lemma interlacingRegion_eq_pi (n : ℕ) (x : Fin (n + 1) → ℝ) :
    interlacingRegion n x = Set.pi Set.univ
      (fun i : Fin n => Icc (x i.castSucc) (x i.succ)) := by
  ext y
  simp only [interlacingRegion, mem_ofPred_eq, mem_pi, mem_univ, forall_const, mem_Icc]

/-- Fixed-endpoint interlacing is compact, including its boundary. -/
lemma isCompact_interlacingRegion (n : ℕ) (x : Fin (n + 1) → ℝ) :
    IsCompact (interlacingRegion n x) := by
  rw [interlacingRegion_eq_pi]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- In particular the region used by the literal restricted measure is measurable. -/
lemma measurableSet_interlacingRegion (n : ℕ) (x : Fin (n + 1) → ℝ) :
    MeasurableSet (interlacingRegion n x) :=
  (isCompact_interlacingRegion n x).measurableSet

/-- Interlacing with an ordered upper tuple gives an ordered lower tuple. -/
lemma monotone_of_mem_interlacingRegion (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : Monotone x) {y : Fin n → ℝ} (hy : y ∈ interlacingRegion n x) :
    Monotone y := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  · have hidx : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    exact (hy i).2.trans ((hx hidx).trans (hy j).1)

/-- The raw Gamma/rpow density expression is measurable for every real shape. -/
lemma measurable_dixonAndersonDensityExpr (n : ℕ) (θ : ℝ)
    (x : Fin (n + 1) → ℝ) : Measurable (dixonAndersonDensityExpr n θ x) := by
  unfold dixonAndersonDensityExpr
  fun_prop

/-- On the source interlacing domain, the real density is nonnegative. -/
lemma dixonAndersonDensityExpr_nonneg (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : Monotone x)
    {y : Fin n → ℝ} (hy : y ∈ interlacingRegion n x) :
    0 ≤ dixonAndersonDensityExpr n θ x y := by
  have hconst : 0 ≤ Real.Gamma (θ * ((n : ℝ) + 1)) / Real.Gamma θ ^ (n + 1) := by
    apply div_nonneg
    · exact (Real.Gamma_pos_of_pos (by positivity)).le
    · exact pow_nonneg (Real.Gamma_pos_of_pos hθ).le _
  have hupper : 0 ≤ ∏ i : Fin (n + 1),
      ∏ j ∈ Finset.univ.filter (fun j => i < j), (x j - x i) ^ (1 - 2 * θ) := by
    apply Finset.prod_nonneg
    intro i _
    apply Finset.prod_nonneg
    intro j hj
    exact Real.rpow_nonneg (sub_nonneg.mpr (hx (Finset.mem_filter.mp hj).2.le)) _
  have hlower : 0 ≤ ∏ i : Fin n,
      ∏ j ∈ Finset.univ.filter (fun j => i < j), (y j - y i) := by
    apply Finset.prod_nonneg
    intro i _
    apply Finset.prod_nonneg
    intro j hj
    exact sub_nonneg.mpr
      (monotone_of_mem_interlacingRegion n x hx hy (Finset.mem_filter.mp hj).2.le)
  have hcross : 0 ≤ ∏ i : Fin n, ∏ j : Fin (n + 1), |y i - x j| ^ (θ - 1) := by
    apply Finset.prod_nonneg
    intro i _
    apply Finset.prod_nonneg
    intro j _
    exact Real.rpow_nonneg (abs_nonneg _) _
  exact mul_nonneg (mul_nonneg (mul_nonneg hconst hupper) hlower) hcross

/-- The literal density measure is absolutely continuous with product Lebesgue measure. -/
lemma dixonAndersonMeasureExpr_absolutelyContinuous (n : ℕ) (θ : ℝ)
    (x : Fin (n + 1) → ℝ) :
    dixonAndersonMeasureExpr n θ x ≪ (volume : Measure (Fin n → ℝ)) := by
  exact (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

/-- The measure is concentrated on the actual closed interlacing region. -/
lemma dixonAndersonMeasureExpr_ae_mem (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ) :
    ∀ᵐ y ∂dixonAndersonMeasureExpr n θ x, y ∈ interlacingRegion n x := by
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (measurableSet_interlacingRegion n x))

/-- The coordinate-polynomial test is continuous on the ambient finite product space. -/
lemma continuous_polynomialEval (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun y => MvPolynomial.eval y p) := p.continuous_eval

/-- Internal finite-mass reduction: continuity and compact support give polynomial integrability.
This does not assert that the source density has finite mass; that remains a separate obligation. -/
lemma polynomial_integrable_of_finite (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ)
    [IsFiniteMeasure (dixonAndersonMeasureExpr n θ x)]
    (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun y => MvPolynomial.eval y p) (dixonAndersonMeasureExpr n θ x) := by
  have hi := (continuous_polynomialEval n p).continuousOn.integrableOn_compact
    (μ := dixonAndersonMeasureExpr n θ x) (isCompact_interlacingRegion n x)
  change Integrable _ ((dixonAndersonMeasureExpr n θ x).restrict (interlacingRegion n x)) at hi
  simpa only [Measure.restrict_eq_self_of_ae_mem
    (dixonAndersonMeasureExpr_ae_mem n θ x)] using hi

end LaguerreGeneral.Internal
