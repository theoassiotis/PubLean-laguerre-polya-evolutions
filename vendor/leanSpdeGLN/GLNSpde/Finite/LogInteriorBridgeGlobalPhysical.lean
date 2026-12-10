module

public import GLNSpde.Finite.LogInteriorBridgeGlobalLaw

/-! The physical decreasing finite GL paths and the edge-scaled logarithmic
coordinates used by the Gibbs convergence argument in Proposition 2.16. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal
namespace GLNSpde
open Draft
variable {n : ℕ}

/-- Reverse log indices and subtract the edge normalization log N. -/
def reverseShiftLogRowPath (c : ℝ) (p : LogRowPath n) : LogRowPath n :=
  ⟨fun t i => p t i.rev - c,
    continuous_pi fun i => ((continuous_apply i.rev).comp p.continuous).sub continuous_const⟩

theorem measurable_reverseShiftLogRowPath (c : ℝ) :
    Measurable (reverseShiftLogRowPath (n := n) c) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact Measurable.of_eval fun i =>
    ((measurable_pi_apply i.rev).comp (ContinuousMap.measurable_eval t)).sub measurable_const

/-- The decreasing logarithms of a strict physical path, including the
edge division by rank. The inherited strict topology makes this map
continuous without a choice of logarithms on a null set. -/
def strictPhysicalEdgeLogPath (q : Path (StrictWPlus n)) : LogRowPath n :=
  ⟨fun t i => ((positiveLogChamberHomeomorph n).symm (q t)).val i.rev - Real.log n,
    continuous_pi fun i =>
      (((continuous_apply i.rev).comp continuous_subtype_val).comp
        ((positiveLogChamberHomeomorph n).symm.continuous.comp q.continuous)).sub continuous_const⟩

theorem measurable_strictPhysicalEdgeLogPath :
    Measurable (strictPhysicalEdgeLogPath (n := n)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro i
  exact (((measurable_pi_apply i.rev).comp measurable_subtype_coe).comp
    ((positiveLogChamberHomeomorph n).symm.measurable.comp
      (ContinuousMap.measurable_eval t))).sub measurable_const

theorem strictPhysicalEdgeLogPath_eq_log_div {q : Path (StrictWPlus n)} (hn : 0 < n)
    (t : Time) (i : Fin n) :
    strictPhysicalEdgeLogPath q t i = Real.log ((q t).val.val i / (n : ℝ)) := by
  change Real.log ((q t).val.val i.rev.rev) - Real.log n = _
  rw [Fin.rev_rev, Real.log_div ((q t).property.2 i).ne' (by exact_mod_cast hn.ne')]

theorem strictPhysicalEdgeLogPath_actual (ω : StrictLogPathSpace n) :
    strictPhysicalEdgeLogPath (strictPhysicalPath ω) = reverseShiftLogRowPath (Real.log n) ω.val := by
  ext t i
  change ((positiveLogChamberHomeomorph n).symm
      ((positiveLogChamberHomeomorph n) (strictLogPathEval t ω))).val i.rev - Real.log n =
    ω.val t i.rev - Real.log n
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The actual physical edge log law is exactly the reversed and shifted
global canonical log law. This is the 1/N scaling in Proposition 2.16. -/
theorem strictPhysicalEdgeLogPath_law (θ : ℝ) (x : StrictY n) :
    (strictPhysicalPathLaw θ (expReverseRow x) : Measure (Path (StrictWPlus n))).map
      strictPhysicalEdgeLogPath =
      (globalLogDoobLaw θ x).map (reverseShiftLogRowPath (Real.log n)) := by
  change ((strictLogPathMeasure θ ((positiveLogChamberHomeomorph n).symm (expReverseRow x))).map
    strictPhysicalPath).map strictPhysicalEdgeLogPath = _
  have hx : (positiveLogChamberHomeomorph n).symm (expReverseRow x) = x :=
    Homeomorph.symm_apply_apply (positiveLogChamberHomeomorph n) x
  rw [hx, Measure.map_map measurable_strictPhysicalEdgeLogPath strictPhysicalPath_measurable]
  have he : strictPhysicalEdgeLogPath ∘ (strictPhysicalPath (n := n)) =
      reverseShiftLogRowPath (Real.log n) ∘ (Subtype.val : StrictLogPathSpace n → LogRowPath n) :=
    funext strictPhysicalEdgeLogPath_actual
  rw [he, ← Measure.map_map (measurable_reverseShiftLogRowPath (Real.log n)) measurable_subtype_coe,
    (strictLogPathMeasure_preserving θ x).map_eq]

/-- Every measurable finite-window bridge observable is transported through
the exact physical logarithmic law. -/
theorem strictPhysicalEdgeLogPath_bridge_map {A : Type} [MeasurableSpace A]
    (θ : ℝ) (x : StrictY n) (F : LogRowPath n → A) (hF : Measurable F) :
    (strictPhysicalPathLaw θ (expReverseRow x) : Measure (Path (StrictWPlus n))).map
      (fun q => F (strictPhysicalEdgeLogPath q)) =
      (globalLogDoobLaw θ x).map (fun p => F (reverseShiftLogRowPath (Real.log n) p)) := by
  change (strictPhysicalPathLaw θ (expReverseRow x) : Measure (Path (StrictWPlus n))).map
    (F ∘ strictPhysicalEdgeLogPath) =
      (globalLogDoobLaw θ x).map (F ∘ reverseShiftLogRowPath (Real.log n))
  rw [← Measure.map_map hF measurable_strictPhysicalEdgeLogPath,
    strictPhysicalEdgeLogPath_law, Measure.map_map hF (measurable_reverseShiftLogRowPath (Real.log n))]

end GLNSpde
