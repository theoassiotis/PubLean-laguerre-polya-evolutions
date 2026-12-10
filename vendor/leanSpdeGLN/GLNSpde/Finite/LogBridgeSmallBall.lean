module

public import GLNSpde.Finite.LogBrownianBridge
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianSchauderSmallBall
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianSchauderWindow

/-! Transport the checked Schauder small-ball event to the actual
unit-variance bridge used in the Gibbs proof. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace GLNSpde
open Draft InterlacingDiffusions.Stochastic

/-- The centered clipped bridge has positive probability of being
uniformly smaller than any positive bound. -/
theorem brownianBridgeResidual_smallBall_pos {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Path ℝ}
    (hB : IsBrownianReal (fun t ω => B ω t) P) (hBm : Measurable B)
    {T : Time} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    0 < P {ω | ∀ t : Time, |brownianBridgeResidual T B t ω| < ε} := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense (α := Time)
  let : Countable D := hD.to_subtype
  let A : Set (Time → ℝ) := {p | ∀ d : D,
    |p d.val - ((min d.val T : Time) : ℝ) / (T : ℝ) * p T| ≤ ε / 2}
  have hAm : MeasurableSet A := by
    rw [show A = ⋂ d : D, {p : Time → ℝ |
      |p d.val - ((min d.val T : Time) : ℝ) / (T : ℝ) * p T| ≤ ε / 2} from
      ofPred_forall _]
    refine MeasurableSet.iInter fun d => ?_
    have hd : Measurable (fun p : Time → ℝ =>
        p d.val - ((min d.val T : Time) : ℝ) / (T : ℝ) * p T) :=
      (measurable_pi_apply d.val).sub ((measurable_pi_apply T).const_mul _)
    exact measurableSet_le (continuous_abs.measurable.comp hd) measurable_const
  let X (ω : Ω) (t : Time) := B ω (min t T)
  let Y (ω : GaussianSequenceSample) (t : Time) := scaledGaussianSchauder T (min t T) ω
  have hXm : Measurable X := Measurable.of_eval fun t =>
    (ContinuousMap.measurable_eval (min t T)).comp hBm
  have hYm : Measurable Y := Measurable.of_eval fun t => measurable_scaledGaussianSchauder T _
  have hXY : P.map X = gaussianSequenceMeasure.map Y :=
    brownianWindow_eq_scaledGaussianSchauder hB.toIsPreBrownianReal
      (fun t => (ContinuousMap.measurable_eval t).comp hBm) T hT
  have hTR : 0 < (T : ℝ) := hT
  let c := Real.sqrt T
  have hc : 0 < c := Real.sqrt_pos.mpr hTR
  let δ := (ε / 2) / c
  have hδ : 0 < δ := div_pos (half_pos hε) hc
  obtain ⟨S, _, hS, hSmall, _⟩ := exists_gaussianSchauderBridge_small_event δ hδ
  have hSY : S ⊆ Y ⁻¹' A := by
    intro ω hω d
    let v := ((min d.val T : Time) : ℝ) / (T : ℝ)
    change |scaledGaussianSchauder T (min d.val T) ω -
      v * scaledGaussianSchauder T (min T T) ω| ≤ ε / 2
    rw [min_self]
    have hEnd : scaledGaussianSchauder T T ω = c * gaussianCoordinate 0 ω := by
      change Real.sqrt T * gaussianSchauderSeries ((T : ℝ) / T) ω = _
      rw [div_self hTR.ne', gaussianSchauderSeries_one]
    rw [hEnd]
    change |c * gaussianSchauderSeries v ω - v * (c * gaussianCoordinate 0 ω)| ≤ ε / 2
    rw [show c * gaussianSchauderSeries v ω - v * (c * gaussianCoordinate 0 ω) =
        c * (gaussianSchauderSeries v ω - v * gaussianCoordinate 0 ω) by ring,
      abs_mul, abs_of_pos hc]
    have h := hSmall ω hω v
    rw [Real.norm_eq_abs] at h
    simpa only [mul_comm c] using ((lt_div_iff₀ hc).mp h).le
  have hX : 0 < P (X ⁻¹' A) := by
    rw [← Measure.map_apply hXm hAm, hXY, Measure.map_apply hYm hAm]
    exact hS.trans_le (measure_mono hSY)
  refine hX.trans_le (measure_mono ?_)
  intro ω hω
  have hdω : ∀ d ∈ D, |brownianBridgeResidual T B d ω| ≤ ε / 2 := by
    intro d hd'
    have h := hω ⟨d, hd'⟩
    simpa only [brownianBridgeResidual, X, min_self] using h
  have hclosed : IsClosed {t : Time | |brownianBridgeResidual T B t ω| ≤ ε / 2} :=
    isClosed_le (brownianBridgeResidualPath T B ω).continuous.abs continuous_const
  intro t
  have h : |brownianBridgeResidual T B t ω| ≤ ε / 2 := by
    apply closure_minimal hdω hclosed
    rw [hd.closure_eq]
    trivial
  exact h.trans_lt (half_lt_self hε)

end GLNSpde
