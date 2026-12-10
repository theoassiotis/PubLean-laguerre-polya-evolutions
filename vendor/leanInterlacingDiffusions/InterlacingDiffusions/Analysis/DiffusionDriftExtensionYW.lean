module

public import InterlacingDiffusions.Analysis.DiffusionDriftExtension
public import InterlacingDiffusions.Analysis.YWModulus

/-! Compact retraction preserves the source YW noise modulus globally,
without assigning a value to the modulus at zero or requiring any values
or regularity of the original coefficient outside its actual interval. -/

@[expose] public section
noncomputable section
open Set
open scoped NNReal
namespace InterlacingDiffusions.Analysis

/-- A nonexpansive interval retraction preserves the literal source noise
bound. Equal projected points use positivity at the original nonzero gap,
so no assumption on ρ0 is introduced. -/
theorem yw_bound_retractCoefficient
    {σ : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    {ρ : ℝ → ℝ} (hρ : YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c,
      x ≠ y → (σ x - σ y) ^ 2 ≤ (K : ℝ) * ρ |x - y|)
    {x y : ℝ} (hxy : x ≠ y) :
    (retractCoefficient σ a c hac x - retractCoefficient σ a c hac y) ^ 2 ≤
      (K : ℝ) * ρ |x - y| := by
  have hxy0 : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  by_cases hp : (projIcc a c hac x : ℝ) = (projIcc a c hac y : ℝ)
  · simp only [retractCoefficient, hp, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg K.coe_nonneg (hρ.positive _ hxy0).le
  · have hp0 : 0 < |(projIcc a c hac x : ℝ) - (projIcc a c hac y : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr hp)
    have hdist : |(projIcc a c hac x : ℝ) - (projIcc a c hac y : ℝ)| ≤ |x - y| := by
      simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
        (LipschitzWith.projIcc hac).dist_le_mul x y
    exact (hnoise _ (projIcc a c hac x).property _ (projIcc a c hac y).property hp).trans
      (mul_le_mul_of_nonneg_left (hρ.monotone hp0 hxy0 hdist) K.coe_nonneg)

end InterlacingDiffusions.Analysis
