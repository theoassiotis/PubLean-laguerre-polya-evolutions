module

public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactConsistency

/-! Comparison of literal killed laws on nested compact regions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The smaller spatial interval and earlier cap give a smaller killed law.
Both solutions may have different auxiliary continuations on the common basis. -/
theorem killedLaw_mono_of_nested {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {l u L U x : ℝ} (hLl : L ≤ l) (hxu : x < u) (hlx : l < x) (huU : u ≤ U)
    (hI : Icc L U ⊆ I) {T V : ℝ≥0} (hT : 0 < T) (hV : 0 < V) (hTV : T ≤ V)
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b l u x T)
    (Q : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun y => Real.sqrt (2*a y)) b L U x V)
    (CS CQ : ℝ≥0) (hCS : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (CS : ℝ))
    (hCQ : ∀ᵐ ω ∂P, ∀ t, ‖Q.noise t ω‖ ≤ (CQ : ℝ)) (t : ℝ≥0) :
    S.killedLaw t ≤ Q.killedLaw t := by
  have he := ScalarStoppedPrefixSDE.nested_consistent_of_regular hB ℱ hBa hind R
    hLl hxu hlx huU hI hT hV hTV S Q CS CQ hCS hCQ
  let aliveS := {ω | t < scalarInteriorExit S.path l u T ω}
  let aliveQ := {ω | t < scalarInteriorExit Q.path L U V ω}
  have hm : MeasurableSet aliveS := by
    apply ℱ.le t
    simpa only [compl_ofPred, not_le, WithTop.coe_lt_coe] using (S.exit_isStoppingTime t).compl
  change Measure.map (S.path t) (P.restrict aliveS) ≤ Measure.map (Q.path t) (P.restrict aliveQ)
  calc
    _ = Measure.map (Q.path t) (P.restrict aliveS) := by
      apply Measure.map_congr
      apply (ae_restrict_iff' hm).mpr
      filter_upwards [he] with ω hω hs
      exact hω.2 t hs.le
    _ ≤ _ := by
      apply Measure.map_mono
      · apply Measure.restrict_mono_ae
        filter_upwards [he] with ω hω hs
        exact hs.trans_le hω.1
      · exact ((Q.adapted t).mono (ℱ.le t)).measurable

end InterlacingDiffusions.Stochastic.ScalarStartLaw
