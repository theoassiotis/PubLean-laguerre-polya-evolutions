module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.GlobalRestartLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftClock

/-! Apply the actual compact killing functional to a conditional path law. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Evaluating a continuous process at an ambient measurable time uses the
same measurable time/path map as the killed kernels. -/
theorem measurable_scalar_observation {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ r, Measurable (X r))
    (hc : ∀ ω, Continuous (fun r => X r ω))
    (r : Ω → ℝ≥0) (hr : Measurable r) : Measurable (fun ω => X (r ω) ω) := by
  have h : (fun ω => X (r ω) ω) =
      measurablePathEvaluation ∘ fun ω => (r ω, fun v => X v ω) :=
    funext fun ω => (measurablePathEvaluation_eq _ (hc ω) (r ω)).symm
  rw [h]
  exact measurable_measurablePathEvaluation.comp (hr.prodMk (Measurable.of_eval hX))

/-- Below both caps, strict survival of the same continuous path is
independent of the chosen cap. -/
theorem scalarInteriorExit_survival_eq_of_lt_caps {Ω : Type*}
    (X : ℝ≥0 → Ω → ℝ) (l u : ℝ) {T V t : ℝ≥0} (htT : t < T) (htV : t < V)
    (ω : Ω) (hX : Continuous (fun r => X r ω)) :
    t < scalarInteriorExit X l u T ω ↔ t < scalarInteriorExit X l u V ω := by
  let f := scalarInteriorSensor X l u
  have hf := scalarInteriorSensor_continuous X l u ω hX
  have h (U : ℝ≥0) (ht : t < U) :
      t < scalarInteriorExit X l u U ω ↔ ∀ s ≤ t, 0 < f s ω := by
    constructor
    · intro hs s hst
      exact boundedClosedExitTime_before f U ω s (hst.trans_lt hs)
    · intro hs
      by_contra! hle
      exact (hs _ hle).not_ge (boundedClosedExitTime_touch f U ω hf (hle.trans_lt ht))
  exact (h T htT).trans (h V htV).symm

/-- Equality of conditional whole-path laws persists when paths are
mapped by a continuous scalar function and observed before compact exit. -/
theorem map_compact_survivors_eq_bind_of_pathLaw {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : A → ℝ≥0 → Ω → ℝ) (hZ : ∀ a r, Measurable (Z a r))
    (hZc : ∀ a ω, Continuous (fun r => Z a r ω))
    (hK : Measurable (fun a => Measure.map (fun ω r => Z a r ω) P))
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ r, Measurable (X r))
    (hXc : ∀ ω, Continuous (fun r => X r ω))
    (ξ : Ω → A) {D : Set Ω}
    (hLaw : Measure.map (fun ω r => X r ω) (P.restrict D) =
      (Measure.map ξ (P.restrict D)).bind (fun a => Measure.map (fun ω r => Z a r ω) P))
    (g : ℝ → ℝ) (hg : Continuous g) (l u : ℝ) (T t : ℝ≥0) :
    Measure.map (g ∘ X t) (P.restrict (D ∩ {ω |
        t < scalarInteriorExit (fun r => g ∘ X r) l u T ω})) =
      (Measure.map ξ (P.restrict D)).bind (fun a =>
        Measure.map (g ∘ Z a t) (P.restrict {ω |
          t < scalarInteriorExit (fun r => g ∘ Z a r) l u T ω})) := by
  let K (a : A) := Measure.map (fun ω r => Z a r ω) P
  let wmap (w : RealPath) (r : ℝ≥0) := g (w r)
  have hwmap : Measurable wmap := Measurable.of_eval (fun r => hg.measurable.comp (measurable_pi_apply r))
  have hMapped : Measurable (fun a => Measure.map (fun ω r => g (Z a r ω)) P) := by
    have hEq (a : A) : Measure.map (fun ω r => g (Z a r ω)) P = Measure.map wmap (K a) :=
      (Measure.map_map hwmap (Measurable.of_eval (hZ a))).symm
    simp_rw [hEq]
    exact (Measure.measurable_map wmap hwmap).comp (show Measurable K from hK)
  have hKilled : Measurable (fun a => Measure.map (g ∘ Z a t) (P.restrict {ω |
      t < scalarInteriorExit (fun r => g ∘ Z a r) l u T ω})) :=
    (measurable_compact_killed_law_of_pathLaw _ (fun a r => hg.measurable.comp (hZ a r))
      (fun a => ae_of_all _ (fun ω => hg.comp (hZc a ω))) hMapped l u T).comp
        (measurable_id.prodMk measurable_const)
  apply Measure.ext
  intro S hS
  let G : Set RealPath := {w | g (w t) ∈ S ∧ t < pathExit l u T (wmap w)}
  have hG : MeasurableSet G := (hS.preimage (hg.measurable.comp (measurable_pi_apply t))).inter
    (measurableSet_lt (α := ℝ≥0) measurable_const ((pathExit_measurable l u T).comp hwmap))
  have hLeft : Measure.map (fun ω r => X r ω) (P.restrict D) G =
      Measure.map (g ∘ X t) (P.restrict (D ∩ {ω |
        t < scalarInteriorExit (fun r => g ∘ X r) l u T ω})) S := by
    have hm := hg.measurable.comp (hX t)
    rw [Measure.map_apply (Measurable.of_eval hX) hG,
      Measure.restrict_apply (hG.preimage (Measurable.of_eval hX)),
      Measure.map_apply hm hS, Measure.restrict_apply (hS.preimage hm)]
    congr 1
    ext ω
    have he := pathExit_eq l u T (wmap (fun r => X r ω)) (hg.comp (hXc ω))
    change (g (X t ω) ∈ S ∧ t < pathExit l u T (wmap (fun r => X r ω))) ∧ ω ∈ D ↔
      g (X t ω) ∈ S ∧ ω ∈ D ∧ t < scalarInteriorExit (fun r => g ∘ X r) l u T ω
    rw [he]
    tauto
  have hRight (a : A) : K a G = Measure.map (g ∘ Z a t) (P.restrict {ω |
      t < scalarInteriorExit (fun r => g ∘ Z a r) l u T ω}) S := by
    change Measure.map (fun ω r => Z a r ω) P G = _
    rw [Measure.map_apply (Measurable.of_eval (hZ a)) hG,
      Measure.map_apply (hg.measurable.comp (hZ a t)) hS,
      Measure.restrict_apply (hS.preimage (hg.measurable.comp (hZ a t)))]
    congr 1
    ext ω
    change (g (Z a t ω) ∈ S ∧ t < pathExit l u T (wmap (fun r => Z a r ω))) ↔
      g (Z a t ω) ∈ S ∧ t < scalarInteriorExit (fun r => g ∘ Z a r) l u T ω
    have he := pathExit_eq l u T (wmap (fun r => Z a r ω)) (hg.comp (hZc a ω))
    rw [he]
    rfl
  rw [← hLeft, hLaw, Measure.bind_apply hG hK.aemeasurable,
    Measure.bind_apply hS hKilled.aemeasurable]
  apply lintegral_congr
  exact hRight

end InterlacingDiffusions.Stochastic.ScalarStartLaw
