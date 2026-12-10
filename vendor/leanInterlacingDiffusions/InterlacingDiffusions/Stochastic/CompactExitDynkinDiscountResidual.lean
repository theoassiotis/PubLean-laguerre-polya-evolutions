module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountRegular
import Mathlib.Tactic

/-! Quantitative control of the exact cap residual. No cap is silently removed
and no common-horizon process is assumed by this finite-prefix estimate. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T)

/-- The exact cap residual is bounded by the deterministic exponential cap
factor times the actual compact spatial bound. -/
theorem discountCapResidual_norm_le (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (rate : ℝ) (v : ℝ → ℝ) (D : ℝ≥0) (hD : ∀ y ∈ Icc l u, ‖v y‖ ≤ (D : ℝ)) (ω : Ω) :
    ‖S.discountCapResidual rate v ω‖ ≤ Real.exp (-rate*(T : ℝ))*(D : ℝ) := by
  by_cases he : scalarInteriorExit S.path l u T ω = T
  · have hy := S.prefix_bounds hT hlx hxu ω le_rfl
    rw [he] at hy
    simp only [discountCapResidual,ite_eq_left he,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hD _ hy) (Real.exp_pos _).le
  · simp only [discountCapResidual,ite_eq_right he,norm_zero]
    exact mul_nonneg (Real.exp_pos _).le D.coe_nonneg

/-- The expected surviving-cap residual has the same explicit exponential
bound. This is valid for the actual raw expectation even before any cap limit. -/
theorem discountCapResidual_integral_norm_le (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (rate : ℝ) (v : ℝ → ℝ) (D : ℝ≥0) (hD : ∀ y ∈ Icc l u, ‖v y‖ ≤ (D : ℝ)) :
    ‖∫ ω, S.discountCapResidual rate v ω ∂P‖ ≤ Real.exp (-rate*(T : ℝ))*(D : ℝ) := by
  simpa using norm_integral_le_of_norm_le_const (μ := P) (f := S.discountCapResidual rate v)
    (Eventually.of_forall (S.discountCapResidual_norm_le hT hlx hxu rate v D hD))

/-- A genuine continuous Poisson candidate supplies its compact residual
constant; no test bound is assumed as an additional analytic input. -/
theorem exists_discountCapResidual_bound (hT : 0 < T) (hlx : l < x) (hxu : x < u)
    (v : ℝ → ℝ) (hv : ContinuousOn v (Icc l u)) :
    ∃ D : ℝ≥0, ∀ rate : ℝ,
      ‖∫ ω, S.discountCapResidual rate v ω ∂P‖ ≤ Real.exp (-rate*(T : ℝ))*(D : ℝ) := by
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hv
  let N : ℝ≥0 := ⟨max D 0,le_max_right _ _⟩
  exact ⟨N,fun rate => S.discountCapResidual_integral_norm_le hT hlx hxu rate v N
    (fun y hy => (hD y hy).trans (le_max_left _ _))⟩

end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
