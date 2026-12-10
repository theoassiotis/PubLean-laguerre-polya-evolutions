module

public import InterlacingDiffusions.Analysis.DiffusionCoefficientApproximation

/-! A Lipschitz drift on the actual compact state interval has a literal
bounded globally Lipschitz extension with the same Lipschitz constant.
This is an equivalent analytic extension step for the local coefficient
existence argument in arXiv:1607.07182v3 §5.1, not an endpoint assertion. -/

@[expose] public section
noncomputable section
open Set
open scoped NNReal
namespace InterlacingDiffusions.Analysis

/-- The actual nearest-point retraction extends a drift with exactly the
same Lipschitz constant as on its actual compact state interval. -/
theorem lipschitzWith_retractCoefficient_of_lipschitzOnWith
    {b : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c) {L : ℝ≥0}
    (hb : LipschitzOnWith L b (Icc a c)) :
    LipschitzWith L (retractCoefficient b a c hac) := by
  change LipschitzWith L (fun x => b (projIcc a c hac x))
  simpa only [mul_one, Function.comp_def, domRestrict_apply] using
    hb.to_restrict.comp (LipschitzWith.projIcc hac)

/-- The bound of the actual compact restriction gives the same bound for
every value of the literal retraction extension. -/
theorem exists_bound_retractCoefficient_of_lipschitzOnWith
    {b : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c) {L : ℝ≥0}
    (hb : LipschitzOnWith L b (Icc a c)) :
    ∃ M : ℝ≥0, ∀ x : ℝ, ‖retractCoefficient b a c hac x‖ ≤ (M : ℝ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb.continuousOn
  refine ⟨Real.toNNReal C, fun x => ?_⟩
  apply retractCoefficient_bounded hac
  intro y hy
  exact (hC y hy).trans (Real.le_coe_toNNReal C)

/-- The extension used by bounded globally Lipschitz reflected constructors
is the literal existing retraction, agrees on both endpoints and the whole
state interval, and needs no assumption on the original drift outside it. -/
theorem bounded_lipschitz_drift_extension_Icc
    (b : ℝ → ℝ) (a c : ℝ) (hac : a ≤ c) (L : ℝ≥0)
    (hb : LipschitzOnWith L b (Icc a c)) :
    ∃ M : ℝ≥0, LipschitzWith L (retractCoefficient b a c hac) ∧
      (∀ x ∈ Icc a c, retractCoefficient b a c hac x = b x) ∧
      (∀ x : ℝ, ‖retractCoefficient b a c hac x‖ ≤ (M : ℝ)) := by
  obtain ⟨M, hM⟩ := exists_bound_retractCoefficient_of_lipschitzOnWith hac hb
  exact ⟨M, lipschitzWith_retractCoefficient_of_lipschitzOnWith hac hb,
    fun _ hx => retractCoefficient_eq hac hx, hM⟩

end InterlacingDiffusions.Analysis
