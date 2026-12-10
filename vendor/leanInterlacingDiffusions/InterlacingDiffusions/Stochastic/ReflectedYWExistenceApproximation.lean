module

public import InterlacingDiffusions.Stochastic.ReflectedLipschitzGlobalExistence
public import InterlacingDiffusions.Analysis.DiffusionCoefficientApproximationFamily
import Mathlib.Tactic

/-! Actual bounded Lipschitz reflected approximants on a common arbitrary
finite prefix, with deterministic wall bounds. This is an actual constructor
stage of general YW existence; no Cauchy or final limit equation is claimed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

lemma norm_le_sum_norms_of_between (x l u : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    ‖x‖ ≤ ‖l‖ + ‖u‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le l, abs_nonneg u]
  · linarith [le_abs_self u, abs_nonneg l]

lemma reflectedPath_bounded_of_stopped_walls {Ω : Type*}
    (D : Ω → Reflection.GlobalData) (l u : Ω → C(ℝ≥0, ℝ)) (T : ℝ≥0) (R : ℝ)
    (hwall : ∀ ω, (D ω).lower = Reflection.stoppedContinuous (l ω) T ∧
      (D ω).upper = Reflection.stoppedContinuous (u ω) T)
    (hbound : ∀ ω t, t ≤ T → ‖l ω t‖ + ‖u ω t‖ ≤ R) :
    ∀ ω t, ‖additiveReflectedPath D t ω‖ ≤ R := by
  intro ω t
  have hL := (Reflection.globalSolution (D ω)).lower_bound t
  have hU := (Reflection.globalSolution (D ω)).upper_bound t
  change (D ω).lower t ≤ additiveReflectedPath D t ω at hL
  change additiveReflectedPath D t ω ≤ (D ω).upper t at hU
  have hb := norm_le_sum_norms_of_between _ _ _ hL hU
  rw [(hwall ω).1, (hwall ω).2] at hb
  exact hb.trans (hbound ω (min t T) (min_le_right t T))

lemma memLp_initial_of_deterministic_wall_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (l u : Ω → C(ℝ≥0, ℝ)) (R : ℝ≥0)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (hbound : ∀ ω, ‖l ω 0‖ + ‖u ω 0‖ ≤ (R : ℝ)) : MemLp ξ 2 P := by
  apply (memLp_const (R : ℝ)).of_le ((hξa.mono (ℱ.le 0)).aestronglyMeasurable)
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg R.coe_nonneg]
    exact (norm_le_sum_norms_of_between _ _ _ (hinitL ω) (hinitU ω)).trans (hbound ω)

end InterlacingDiffusions.Stochastic
