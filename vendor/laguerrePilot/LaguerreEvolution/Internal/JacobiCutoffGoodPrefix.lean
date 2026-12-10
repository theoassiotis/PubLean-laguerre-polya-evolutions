module

public import LaguerreEvolution.Internal.JacobiGapExitCompatibility
import Mathlib.Tactic

/-! Actual whole-prefix equality from common-gap-exit compatibility whenever
one continuous path keeps all distinct absolute gaps strictly above η. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma jacobi_cutoff_eq_on_good_prefix_of_common_exit (n : ℕ) (η : ℝ)
    (X Y : ℝ≥0 → Fin n → ℝ) (hX : Continuous X) (hY : Continuous Y) (T : ℝ≥0)
    (hgood : ∀ s ≤ T,∀ i j,i ≠ j → η < |X s i-X s j|)
    (hcompat : ∀ s,X (min s (boundedClosedExitTime
      (fun (t : ℝ≥0) (_ : Unit) => min (jacobiGapSensor n η (X t)) (jacobiGapSensor n η (Y t))) T ()))=
      Y (min s (boundedClosedExitTime
      (fun (t : ℝ≥0) (_ : Unit) => min (jacobiGapSensor n η (X t)) (jacobiGapSensor n η (Y t))) T ()))) :
    ∀ s ≤ T,X s=Y s := by
  let f := fun (t : ℝ≥0) (_ : Unit) => min (jacobiGapSensor n η (X t)) (jacobiGapSensor n η (Y t))
  let ρ := boundedClosedExitTime f T ()
  have hc : Continuous (fun t => f t ()) :=
    ((jacobiGapSensor_continuous n η).comp hX).min ((jacobiGapSensor_continuous n η).comp hY)
  have hρT : ρ ≤ T := boundedClosedExitTime_le f T ()
  have hxy : X ρ=Y ρ := by
    have h := hcompat ρ
    change X (min ρ ρ)=Y (min ρ ρ) at h
    simpa only [min_self] using h
  have hpos : 0 < f ρ () := by
    dsimp only [f]
    rw [← hxy,min_self]
    exact (jacobiGapSensor_pos_iff n η (X ρ)).mpr (hgood ρ hρT)
  have he : ρ=T := by
    apply le_antisymm hρT
    by_contra hnot
    have ht := boundedClosedExitTime_touch f T () hc (lt_of_not_ge hnot)
    exact (not_le_of_gt hpos) ht
  intro s hs
  have h := hcompat s
  change X (min s ρ)=Y (min s ρ) at h
  simpa only [he,min_eq_left hs] using h
end LaguerreGeneral.Internal
