module

public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeExistence
public import InterlacingDiffusions.Stochastic.PrefixCoefficientCongruence
public import InterlacingDiffusions.Analysis.DiffusionDriftExtensionYW
import Mathlib.Tactic

/-! Actual two-wall lifetime existence inside a fixed compact state strip.
Only coefficient values on that strip enter the hypotheses; literal retractions
construct the global coefficients used internally. Physical open-interval
exhaustion and endpoint classification are separate obligations. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Deterministic norm cap for two ordered initial wall values in a compact
strip. It is used only to select the actual combined norm/gap clocks. -/
def compactWallNormBound (a c : ℝ) : ℝ≥0 := ⟨2 * (|a| + |c|), by positivity⟩

theorem exists_reflected_yw_compact_wall_lifetime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (b σ : ℝ → ℝ) (a c : ℝ) (hac : a ≤ c) (Lb : ℝ≥0)
    (hb : LipschitzOnWith Lb b (Icc a c)) (hσ : ContinuousOn σ (Icc a c))
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ) (K : ℝ≥0)
    (hnoise : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c,
      x ≠ y → (σ x - σ y)^2 ≤ (K : ℝ) * ρ |x-y|)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (l u : Ω → C(ℝ≥0, ℝ))
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hgap : ∀ ω, l ω 0 < u ω 0)
    (hinitL : ∀ ω, l ω 0 ≤ ξ ω) (hinitU : ∀ ω, ξ ω ≤ u ω 0)
    (hwallDomain : ∀ ω t, a ≤ l ω t ∧ u ω t ≤ c) :
    Nonempty (ReflectedYWLifetimeSolution P B hB ℱ hBa hind σ b
      (compactWallNormBound a c) ξ l u) := by
  let be := Analysis.retractCoefficient b a c hac
  let σe := Analysis.retractCoefficient σ a c hac
  have hbe : LipschitzWith Lb be :=
    Analysis.lipschitzWith_retractCoefficient_of_lipschitzOnWith hac hb
  have hσe : Continuous σe := (Analysis.retractCoefficient_uniformContinuous hac hσ).continuous
  have hnoisee : ∀ x y : ℝ, x ≠ y → (σe x - σe y)^2 ≤ (K : ℝ) * ρ |x-y| := by
    intro x y hxy
    exact Analysis.yw_bound_retractCoefficient hac hρ K hnoise hxy
  have hinitBound : ∀ ω, ‖l ω 0‖ + ‖u ω 0‖ ≤ (compactWallNormBound a c : ℝ) := by
    intro ω
    have hd := hwallDomain ω 0
    have hs := (hgap ω).le
    have hL := norm_le_sum_norms_of_between (l ω 0) a c hd.1 (hs.trans hd.2)
    have hU := norm_le_sum_norms_of_between (u ω 0) a c (hd.1.trans hs) hd.2
    change ‖l ω 0‖ + ‖u ω 0‖ ≤ 2 * (|a| + |c|)
    rw [Real.norm_eq_abs a, Real.norm_eq_abs c] at hL hU
    linarith
  obtain ⟨S⟩ := exists_reflected_yw_wall_lifetime hB ℱ hBa hind hnull be σe Lb
    (compactWallNormBound a c) hbe hσe hρ K hnoisee ξ hξa l u hl hu hgap hinitL hinitU hinitBound
  have hdomain (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, t ≤ ywLifetimeClock l u (compactWallNormBound a c) n ω →
      (S.prefix_data n).path t ω ∈ Icc a c := by
    filter_upwards [(S.prefix_data n).lower_bound, (S.prefix_data n).upper_bound] with ω hL hU t ht
    exact ⟨(hwallDomain ω t).1.trans (hL t ht), (hU t ht).trans (hwallDomain ω t).2⟩
  refine ⟨S.congrCoefficients σ b ?_ ?_⟩
  · intro n
    filter_upwards [hdomain n] with ω hd t ht
    exact Analysis.retractCoefficient_eq hac (hd t ht)
  · intro n
    filter_upwards [hdomain n] with ω hd t ht
    exact Analysis.retractCoefficient_eq hac (hd t ht)

end InterlacingDiffusions.Stochastic
