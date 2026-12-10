module

public import InterlacingDiffusions.Stochastic.ScalarBrownianAtomBound
public import InterlacingDiffusions.Analysis.ScalarDiffusionInteriorSDE
import Mathlib.Tactic

/-! Pointwise atomlessness of actual killed compact observations once the
source coordinate has been transformed to unit noise before the actual exit. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u x : ℝ} {T : ℝ≥0}
  (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind σ b l u x T)

/-- The actual killed law is atomless at a fixed positive time if its
transformed coordinates have unit noise and bounded drift up to exit. -/
theorem killedLaw_singleton_of_unit_noise (f : ℝ → ℝ) (hf : Measurable f)
    {K : ℝ} (hK : 0 ≤ K)
    (hrep : ∀ᵐ ω ∂P, ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t < scalarInteriorExit S.path l u T ω →
      |(f (S.path t ω)-f (S.path s ω))-(B t ω-B s ω)| ≤ K*((t : ℝ)-(s : ℝ)))
    {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    S.killedLaw t {y} = 0 := by
  have hm := ((S.adapted t).mono (ℱ.le t)).measurable
  rw [killedLaw, Measure.map_apply hm (measurableSet_singleton y),
    Measure.restrict_apply (hm (measurableSet_singleton y))]
  let U : ℝ≥0 → Ω → ℝ := fun s ω => f y - f (S.path s ω)
  have hU (s : ℝ≥0) : Measurable[ℱ s] (U s) :=
    measurable_const.sub (hf.comp (S.adapted s).measurable)
  apply brownian_event_null_of_increment_bound hB hBa hind ht hU hK
  intro s hst
  filter_upwards [hrep] with ω hω hA
  have hy : S.path t ω = y := hA.1
  have hh := hω hst.le hA.2
  rw [hy] at hh
  simpa only [U, abs_sub_comm] using hh

end InterlacingDiffusions.Stochastic.ScalarStoppedPrefixSDE
