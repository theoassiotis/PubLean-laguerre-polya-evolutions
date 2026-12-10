module

public import InterlacingDiffusions.Kernel.IndependentTriple
public import Mathlib.Probability.BrownianMotion.Basic

/-! Actual Brownian-law preservation for an independent Y-only tilt.
This module does not yet assert the common-filtration increment condition or
consistency of different finite-horizon changes of law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace InterlacingDiffusions.Stochastic

/-- Brownian finite-dimensional laws transfer through equality of path laws;
absolute continuity transfers almost-sure path continuity. -/
theorem isBrownianReal_of_path_law {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hBm : Measurable (fun ω t => B t ω)) (hB : IsBrownianReal B P)
    (hac : Q ≪ P) (hlaw : Q.map (fun ω t => B t ω) = P.map (fun ω t => B t ω)) :
    IsBrownianReal B Q := by
  refine ⟨⟨fun I => ?_⟩, hac.ae_le hB.cont⟩
  have hm : Measurable (fun f : ℝ≥0 → ℝ => I.restrict f) := by
    exact Measurable.of_eval (fun i => measurable_pi_apply (i : ℝ≥0))
  refine ⟨(hm.comp hBm).aemeasurable, ?_⟩
  calc
    Q.map (fun ω => I.restrict (B · ω)) =
        (Q.map (fun ω t => B t ω)).map (fun f => I.restrict f) :=
      (Measure.map_map hm hBm).symm
    _ = (P.map (fun ω t => B t ω)).map (fun f => I.restrict f) := by rw [hlaw]
    _ = P.map (fun ω => I.restrict (B · ω)) := Measure.map_map hm hBm
    _ = _ := (hB.hasLaw I).map_eq

/-- The actual noise process retains its Brownian law under an independent
unit-mass Y-only reweighting. Joint-filtration independence is separate. -/
theorem independent_tilt_isBrownianReal {Ω C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (Y : Ω → C) (w : C → ℝ≥0∞)
    (hBm : Measurable (fun ω t => B t ω)) (hB : IsBrownianReal B P)
    (hY : Measurable Y) (hw : Measurable w)
    (hind : IndepFun (fun ω t => B t ω) Y P)
    (hmass : ∫⁻ y, w y ∂P.map Y = 1) :
    IsBrownianReal B (P.withDensity (w ∘ Y)) :=
  isBrownianReal_of_path_law P _ B hBm hB (withDensity_absolutelyContinuous P _)
    (independent_tilt_first_law P _ Y w hBm hY hw hind hmass)

/-- A Brownian increment is independent of its whole noise past together with
an independent autonomous observable. Independence is joint, not merely pairwise. -/
theorem brownian_increment_indep_joint_past {Ω C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (Y : Ω → C)
    (hBm : Measurable (fun ω t => B t ω)) (hB : IsBrownianReal B P)
    (hY : Measurable Y) (hind : IndepFun (fun ω t => B t ω) Y P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    IndepFun (fun ω => B t ω - B s ω)
      (fun ω => ((fun u : Set.Iic s => B u ω), Y ω)) P := by
  have hinc : Measurable (fun f : ℝ≥0 → ℝ => f t - f s) :=
    (measurable_pi_apply t).sub (measurable_pi_apply s)
  have hpast : Measurable (fun f : ℝ≥0 → ℝ => fun u : Set.Iic s => f u) :=
    Measurable.of_eval (fun u => measurable_pi_apply (u : ℝ≥0))
  have hp := (hB.toIsPreBrownianReal.indepFun_shift s).comp
    (measurable_pi_apply (t - s)) measurable_id
  have hp' : IndepFun (fun ω => B t ω - B s ω)
      (fun ω => fun u : Set.Iic s => B u ω) P := by
    simpa only [Function.comp_def, id_eq, add_tsub_cancel_of_le hst] using hp
  have hpair := hind.comp (hinc.prodMk hpast) measurable_id
  apply indepFun_pair_of_indep_blocks P _ _ Y
    (hinc.comp hBm) (hpast.comp hBm) hY hp'
  simpa only [Function.comp_def, id_eq] using hpair

/-- An actual unit Y-only tilt preserves the noise increment's independence
from its whole Brownian past together with the entire autonomous observable. -/
theorem independent_tilt_increment_indep_joint_past {Ω C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (Y : Ω → C) (w : C → ℝ≥0∞)
    (hBm : Measurable (fun ω t => B t ω)) (hB : IsBrownianReal B P)
    (hY : Measurable Y) (hw : Measurable w)
    (hind : IndepFun (fun ω t => B t ω) Y P)
    (hmass : ∫⁻ y, w y ∂P.map Y = 1) (s t : ℝ≥0) (hst : s ≤ t) :
    IndepFun (fun ω => B t ω - B s ω)
      (fun ω => ((fun u : Set.Iic s => B u ω), Y ω))
      (P.withDensity (w ∘ Y)) := by
  have := isProbabilityMeasure_observable_tilt P Y w hY hw hmass
  exact brownian_increment_indep_joint_past _ B Y hBm
    (independent_tilt_isBrownianReal P B Y w hBm hB hY hw hind hmass) hY
    (independent_tilt_indepFun P _ Y w hBm hY hw hind hmass) s t hst

end InterlacingDiffusions.Stochastic
