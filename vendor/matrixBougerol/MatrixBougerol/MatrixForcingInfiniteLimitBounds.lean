module

public import MatrixBougerol.RowNormDecayForcingBounds
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-! Ordinary pathwise Bochner integrability of the actual forcing drift from
a global exponential matrix envelope. No expected moments are required. -/

@[expose] public section

open Set Filter MeasureTheory Matrix
open scoped NNReal Topology Matrix.Norms.L2Operator
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.RowNormDecayForcingBounds

namespace MatrixBougerol.MatrixForcingInfiniteLimitBounds

theorem integrableOn_of_global_exponential_envelope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0 → E) (hf : Continuous f) (C c : ℝ) (hc : 0 < c)
    (henv : ∀ t : ℝ≥0, ‖f t‖ ≤ C * Real.exp (-c * (t : ℝ))) :
    IntegrableOn (fun u : ℝ => f u.toNNReal) (Ici 0) volume := by
  have hExp : IntegrableOn (fun u : ℝ => C * Real.exp (-c*u)) (Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      ((exp_neg_integrableOn_Ioi 0 hc).const_mul C)
  apply hExp.mono' (hf.comp continuous_real_toNNReal).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
  simpa only [Function.comp_apply, Real.coe_toNNReal u hu] using henv u.toNNReal

theorem forcingDrift_integrableOn_of_global_envelope
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : ℝ≥0 → Matrix n n ℂ) (hMc : Continuous M) (C c μ : ℝ) (hc : 0 < c)
    (henv : ∀ t : ℝ≥0, ‖M t‖ ≤ C * Real.exp (-c*(t : ℝ))) :
    IntegrableOn (fun u : ℝ => forcingDrift μ (M u.toNNReal)) (Ici 0) volume := by
  exact integrableOn_of_global_exponential_envelope
    (fun t => forcingDrift μ (M t)) ((continuous_forcingDrift μ).comp hMc)
    (|Real.sqrt 2 * μ| * C^2) (2*c) (by positivity)
    (forcingDrift_exponential_bound M C c μ henv)

end MatrixBougerol.MatrixForcingInfiniteLimitBounds
