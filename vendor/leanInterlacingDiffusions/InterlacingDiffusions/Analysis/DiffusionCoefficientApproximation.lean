module

public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Bounded globally Lipschitz approximations of continuous coefficients on
compact state intervals. This is an analytic prerequisite for the general
(YW) approximation/existence argument, not a solution-existence theorem.
Only continuity on the stated compact interval is assumed. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology NNReal ContDiff
namespace InterlacingDiffusions.Analysis

/-- Extend a coefficient from its actual compact state interval by the
literal nearest-point retraction, including both endpoints. -/
def retractCoefficient (σ : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (x : ℝ) : ℝ :=
  σ (projIcc a b hab x)

lemma retractCoefficient_eq {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {x : ℝ} (hx : x ∈ Icc a b) : retractCoefficient σ a b hab x = σ x := by
  rw [retractCoefficient, projIcc_of_mem hab hx]

lemma retractCoefficient_uniformContinuous {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hσ : ContinuousOn σ (Icc a b)) : UniformContinuous (retractCoefficient σ a b hab) := by
  have hr : UniformContinuous ((Icc a b).domRestrict σ) :=
    CompactSpace.uniformContinuous_of_continuous hσ.domRestrict
  exact hr.comp (LipschitzWith.projIcc hab).uniformContinuous

lemma retractCoefficient_bounded {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (M : ℝ)
    (hM : ∀ x ∈ Icc a b, ‖σ x‖ ≤ M) (x : ℝ) :
    ‖retractCoefficient σ a b hab x‖ ≤ M :=
  hM (projIcc a b hab x) (projIcc a b hab x).property

/-- A C¹ coefficient on a compact state interval has an actual globally
Lipschitz and bounded retraction extension. -/
lemma exists_lipschitz_retractCoefficient {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hσ : ContDiffOn ℝ 1 σ (Icc a b)) :
    ∃ L : ℝ≥0, LipschitzWith L (retractCoefficient σ a b hab) := by
  obtain ⟨L, hL⟩ := hσ.exists_lipschitzOnWith (by norm_num) (convex_Icc a b) isCompact_Icc
  refine ⟨L, ?_⟩
  change LipschitzWith L (fun x => σ (projIcc a b hab x))
  simpa only [mul_one, Function.comp_def, domRestrict_apply] using
    hL.to_restrict.comp (LipschitzWith.projIcc hab)

/-- Actual globally bounded Lipschitz approximants, obtained by the checked
convolution smooth-approximation theorem and compact retraction. The cap is
controlled by the actual source coefficient bound plus ε. -/
theorem exists_bounded_lipschitz_approximation_Icc (σ : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hσ : ContinuousOn σ (Icc a b)) (M : ℝ≥0)
    (hM : ∀ x ∈ Icc a b, ‖σ x‖ ≤ (M : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ∃ L : ℝ≥0, LipschitzWith L f ∧
      (∀ x ∈ Icc a b, ‖f x - σ x‖ ≤ ε) ∧ (∀ x, ‖f x‖ ≤ (M : ℝ) + ε) := by
  obtain ⟨g, hg, herror⟩ :=
    (retractCoefficient_uniformContinuous hab hσ).exists_contDiff_dist_le hε
  have hg1 : ContDiffOn ℝ 1 g (Icc a b) := (hg.of_le (by simp)).contDiffOn
  obtain ⟨L, hL⟩ := exists_lipschitz_retractCoefficient hab hg1
  refine ⟨retractCoefficient g a b hab, L, hL, ?_, ?_⟩
  · intro x hx
    rw [retractCoefficient_eq hab hx]
    have h := herror x
    rw [retractCoefficient_eq hab hx, Real.dist_eq] at h
    exact (by simpa only [Real.norm_eq_abs] using h.le)
  · intro x
    let y : Icc a b := projIcc a b hab x
    have herr : ‖g y - σ y‖ < ε := by
      have h := herror y
      rw [retractCoefficient_eq hab y.property, Real.dist_eq] at h
      simpa only [Real.norm_eq_abs] using h
    change ‖g y‖ ≤ (M : ℝ) + ε
    calc
      ‖g y‖ ≤ ‖g y - σ y‖ + ‖σ y‖ := norm_le_norm_sub_add _ _
      _ ≤ ε + (M : ℝ) := add_le_add herr.le (hM y y.property)
      _ = (M : ℝ) + ε := by ring

/-- The coefficient cap required above is itself supplied by compactness,
so the approximation theorem needs no additional global boundedness input. -/
theorem exists_bounded_lipschitz_approximation_Icc_of_continuousOn (σ : ℝ → ℝ)
    (a b : ℝ) (hab : a ≤ b) (hσ : ContinuousOn σ (Icc a b)) :
    ∃ M : ℝ≥0, (∀ x ∈ Icc a b, ‖σ x‖ ≤ (M : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, ∃ L : ℝ≥0, LipschitzWith L f ∧
        (∀ x ∈ Icc a b, ‖f x - σ x‖ ≤ ε) ∧ (∀ x, ‖f x‖ ≤ (M : ℝ) + ε) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ
  have hM : ∀ x ∈ Icc a b, ‖σ x‖ ≤ (Real.toNNReal C : ℝ) :=
    fun x hx => (hC x hx).trans (Real.le_coe_toNNReal C)
  exact ⟨Real.toNNReal C, hM, fun ε hε =>
    exists_bounded_lipschitz_approximation_Icc σ a b hab hσ (Real.toNNReal C) hM ε hε⟩

end InterlacingDiffusions.Analysis
