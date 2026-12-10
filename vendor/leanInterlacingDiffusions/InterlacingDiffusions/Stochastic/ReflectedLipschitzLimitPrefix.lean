module

public import LaguerreEvolution.Internal.PredictableStepApproximation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Replace a coefficient process by a common-event prefix-equal process in
actual drift and canonical stochastic-integral representations. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Common-event process equality on the horizon gives common-event equality
of every actual drift prefix integral, without continuity assumptions. -/
lemma prefix_equal_drift_integrals
    (Y Z : ℝ≥0 → Ω → ℝ) (b : ℝ → ℝ) (T : ℝ≥0)
    (heq : ∀ᵐ ω ∂P, ∀ s ≤ T, Y s ω = Z s ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (Y r.toNNReal ω)) =
        ∫ r in Ioc (0 : ℝ) (t : ℝ), b (Z r.toNNReal ω) := by
  filter_upwards [heq] with ω hω t ht
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  change b (Y r.toNNReal ω) = b (Z r.toNNReal ω)
  rw [hω r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)]

/-- Prefix equality suffices for actual product-AE equality of the horizon
integrands, so an existing canonical Itô representation can use the same H. -/
lemma prefix_equal_horizonIntegrand
    (Y Z : ℝ≥0 → Ω → ℝ) (σ : ℝ → ℝ) (T : ℝ≥0)
    (heq : ∀ᵐ ω ∂P, ∀ s ≤ T, Y s ω = Z s ω) :
    ∀ t ≤ T, horizonIntegrand (fun s ω => σ (Y s ω)) t =ᵐ[volume.prod P]
      horizonIntegrand (fun s ω => σ (Z s ω)) t := by
  intro t ht
  have heqprod : ∀ᵐ z : ℝ × Ω ∂volume.prod P,
      ∀ s ≤ T, Y s z.2 = Z s z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae heq
  filter_upwards [heqprod] with z hz
  by_cases hwindow : z ∈ itoTimeWindow t
  · have hs : z.1.toNNReal ≤ T :=
      (Real.toNNReal_le_iff_le_coe.mpr hwindow.2).trans ht
    simp only [horizonIntegrand, indicator_of_mem hwindow, hz _ hs]
  · simp only [horizonIntegrand, indicator_of_notMem hwindow]

end InterlacingDiffusions.Stochastic
