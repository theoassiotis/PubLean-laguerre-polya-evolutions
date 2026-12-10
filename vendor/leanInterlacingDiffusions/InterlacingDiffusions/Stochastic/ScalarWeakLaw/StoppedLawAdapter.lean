module

public import InterlacingDiffusions.Stochastic.ScalarWeakLaw.ScalarAdapter
public import InterlacingDiffusions.Analysis.ScalarDiffusionStopped

/-! Law-measurable evaluation for compact survival and killed marginals. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic
namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

abbrev RealPath := ℝ≥0 → ℝ

def pathSensor (l u : ℝ) (t : ℝ≥0) (w : RealPath) : ℝ :=
  min (w t-l) (u-w t)

def pathSurvival (l u : ℝ) (t : ℝ≥0) : Set RealPath :=
  (closedPrefixEvent (pathSensor l u) t)ᶜ

theorem pathSurvival_measurable (l u : ℝ) (t : ℝ≥0) :
    MeasurableSet (pathSurvival l u t) := by
  apply MeasurableSet.compl
  simp only [closedPrefixEvent, ofPred_forall, ofPred_exists]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro k
  exact measurableSet_lt
    (((measurable_pi_apply _).sub measurable_const).min
      (measurable_const.sub (measurable_pi_apply _))) measurable_const

theorem survival_path_iff {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) (T t : ℝ≥0) (ht : t < T) (ω : Ω)
    (hc : Continuous (fun s => X s ω)) :
    (fun s => X s ω) ∈ pathSurvival l u t ↔ t < scalarInteriorExit X l u T ω := by
  change (¬ ω ∈ closedPrefixEvent (scalarInteriorSensor X l u) t) ↔ _
  rw [← boundedClosedExitTime_le_iff_closedPrefixEvent_of_continuous
    (scalarInteriorSensor X l u) T t ht ω (scalarInteriorSensor_continuous X l u ω hc)]
  exact not_le

/-- The literal compact-exit killed marginal is a measurable functional of the
whole source path. Observation is strictly before the forced killing horizon.
The state map may in particular be a fixed genuine inverse-scale extension. -/
theorem compact_killedLaw_as_pathLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (g : ℝ → ℝ) (hgm : Measurable g) (l u : ℝ) (T t : ℝ≥0) (ht : t < T) :
    (P.restrict {ω | t < scalarInteriorExit X l u T ω}).map (fun ω => g (X t ω)) =
    ((P.map (fun ω s => X s ω)).restrict (pathSurvival l u t)).map (fun w => g (w t)) := by
  have hpath : Measurable (fun ω s => X s ω) := Measurable.of_eval hXm
  rw [Measure.restrict_map hpath (pathSurvival_measurable l u t)]
  change _ = ((P.restrict ((fun ω s => X s ω) ⁻¹' pathSurvival l u t)).map
    (fun ω s => X s ω)).map (g ∘ (fun w : RealPath => w t))
  rw [Measure.map_map (hgm.comp (measurable_pi_apply t)) hpath]
  apply congrArg (fun μ : Measure Ω => μ.map (fun ω => g (X t ω)))
  apply Measure.restrict_congr_set
  filter_upwards [hXc] with ω hc
  exact propext (survival_path_iff X l u T t ht ω hc).symm

/-- Actual whole-path law equality transports the compact killed marginal,
including its survival mass, across different probability spaces. No weak-law
conclusion is inferred merely from same-space pathwise uniqueness. -/
theorem compact_killedLaw_eq_of_pathLaw {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'}
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun s => X s ω))
    (hYc : ∀ᵐ ω ∂Q, Continuous (fun s => Y s ω))
    (hlaw : P.map (fun ω s => X s ω) = Q.map (fun ω s => Y s ω))
    (g : ℝ → ℝ) (hgm : Measurable g) (l u : ℝ) (T t : ℝ≥0) (ht : t < T) :
    (P.restrict {ω | t < scalarInteriorExit X l u T ω}).map (fun ω => g (X t ω)) =
    (Q.restrict {ω | t < scalarInteriorExit Y l u T ω}).map (fun ω => g (Y t ω)) := by
  rw [compact_killedLaw_as_pathLaw P X hXm hXc g hgm l u T t ht,
    compact_killedLaw_as_pathLaw Q Y hYm hYc g hgm l u T t ht, hlaw]

end InterlacingDiffusions.Stochastic.ScalarWeakLaw
