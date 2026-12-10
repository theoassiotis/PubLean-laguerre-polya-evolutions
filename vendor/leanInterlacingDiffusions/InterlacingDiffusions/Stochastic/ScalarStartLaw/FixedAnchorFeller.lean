module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCrossing
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Positive-time Feller continuity of the actual compact killed scalar laws
under (R), including vanishing of the killed tests at both endpoints. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw.FixedAnchorRawScalarFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {A C l u : ℝ} {I : Set ℝ}
    (F : FixedAnchorRawScalarFamily P B hB ℱ hBa hind a b A C)

def strictSurvival (x : Ioo A C) (l u : ℝ) (t : ℝ≥0) : Set Ω :=
  {ω | t < scalarInteriorExit (F.path x) l u (t+1) ω}

private theorem strictSurvival_measurable (x : Ioo A C) (l u : ℝ) (t : ℝ≥0) :
    MeasurableSet (F.strictSurvival x l u t) := by
  have hs := scalarInteriorExit_isStoppingTime ℱ (F.path x) l u (t+1)
    (F.adapted x) (F.continuous_path x) t
  change MeasurableSet {ω | t < scalarInteriorExit (F.path x) l u (t+1) ω}
  exact ℱ.le t _ (by simpa only [WithTop.coe_le_coe, compl_ofPred, not_le] using hs.compl)

/-- The law of the actual scalar coordinate restricted to survival in the
open interval through the observation. The computational cap exceeds the
observation and so has no effect on the measure. -/
def compactKilledLaw (x : Ioo A C) (l u : ℝ) (t : ℝ≥0) : Measure ℝ :=
  Measure.map (F.path x t) (P.restrict (F.strictSurvival x l u t))

/-- Every physical stopped prefix with the same source path and cap beyond
the observation gives exactly the same killed marginal. -/
theorem compactKilledLaw_eq_prefix (x : Ioo A C) (l u : ℝ) (t : ℝ≥0)
    {T : ℝ≥0} (htT : t < T)
    (S : ScalarStoppedPrefixSDE P B hB ℱ hBa hind
      (fun z => Real.sqrt (2*a z)) b l u x.val T)
    (hPath : S.path = F.path x) :
    F.compactKilledLaw x l u t = S.killedLaw t := by
  have hTc : t < t+1 := lt_add_of_pos_right _ (by norm_num)
  have hS : F.strictSurvival x l u t =
      {ω | t < scalarInteriorExit (F.path x) l u T ω} := by
    ext ω
    change t < scalarInteriorExit (F.path x) l u (t+1) ω ↔ _
    rw [scalarInteriorExit_survives_iff _ _ _ hTc ω (F.continuous_path x ω)]
    exact (scalarInteriorExit_survives_iff _ _ _ htT ω (F.continuous_path x ω)).symm
  rw [compactKilledLaw, ScalarStoppedPrefixSDE.killedLaw, hPath, hS]

/-- The law extends by the zero measure at either endpoint of the compact
interval, since an endpoint start is killed immediately. -/
theorem compactKilledLaw_eq_zero_of_initial_not_mem (x : Ioo A C) (l u : ℝ)
    (hx : x.val ∉ Ioo l u) (t : ℝ≥0) :
    F.compactKilledLaw x l u t = 0 := by
  have hTc : t < t+1 := lt_add_of_pos_right _ (by norm_num)
  have hs : F.strictSurvival x l u t = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    have h0 := (scalarInteriorExit_survives_iff _ _ _ hTc ω (F.continuous_path x ω)).1 hω 0 zero_le
    exact hx ((F.initial x ω) ▸ h0)
  simp [compactKilledLaw, hs]

private theorem compactKilledLaw_integral_eq (x : Ioo A C) (l u : ℝ) (t : ℝ≥0)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂(F.compactKilledLaw x l u t) =
      ∫ ω, (F.strictSurvival x l u t).indicator (fun ω => f (F.path x t ω)) ω ∂P := by
  rw [compactKilledLaw, integral_map ((F.adapted x t).mono (ℱ.le t)).measurable.aemeasurable
    hf.aestronglyMeasurable, integral_indicator (F.strictSurvival_measurable x l u t)]

/-- At every fixed positive observation time the killed transition operator
maps bounded continuous tests to functions continuous on the closed compact
interval, with both endpoint values zero. Only (R) on an enclosing strip is
required. -/
theorem continuous_compactKilledLaw_integral
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc A C ⊆ I)
    (hAl : A < l) (huC : u < C) {t : ℝ≥0} (ht : 0 < t)
    (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ≥0) (hM : ∀ y, ‖f y‖ ≤ (M : ℝ)) :
    Continuous (fun x : Icc l u =>
      ∫ y, f y ∂(F.compactKilledLaw
        ⟨x.val, hAl.trans_le x.property.1, x.property.2.trans_lt huC⟩ l u t)) := by
  let J := fun x : Icc l u => (⟨x.val, hAl.trans_le x.property.1, x.property.2.trans_lt huC⟩ : Ioo A C)
  have hJ : Continuous J := continuous_subtype_val.subtype_mk _
  let H := fun x => (F.strictSurvival x l u t).indicator (fun ω => f (F.path x t ω))
  change Continuous (fun x : Icc l u => ∫ y, f y ∂(F.compactKilledLaw (J x) l u t))
  simp_rw [compactKilledLaw_integral_eq F _ l u t hf]
  change Continuous (fun x : Icc l u => ∫ ω, H (J x) ω ∂P)
  apply continuous_iff_seqContinuous.mpr
  intro xs x hx
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hTx : Tendsto (fun n => J (xs (ns n))) atTop (𝓝 (J x)) :=
    (hJ.tendsto x).comp (hx.comp hns)
  obtain ⟨ms, _, hU⟩ := F.subsequence_uniform _ (J x) hTx t
  refine ⟨ms, ?_⟩
  let T := t+1
  have htT : t < T := lt_add_of_pos_right _ (by norm_num)
  have hT := ht.trans htT
  have hCross := F.ae_strict_crossing R hI hAl huC (J x) x.property T hT
  have hNe := F.ae_exit_ne_observation R hI hAl huC (J x) x.property ht htT
  apply tendsto_integral_of_dominated_convergence (fun _ => (M : ℝ))
  · intro n
    let z := J (xs (ns (ms n)))
    exact ((hf.measurable.comp ((F.adapted z t).mono (ℱ.le t)).measurable).indicator
      (F.strictSurvival_measurable z l u t)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro ω
    by_cases hω : ω ∈ F.strictSurvival (J (xs (ns (ms n)))) l u t
    · simpa only [H, indicator_of_mem hω] using hM (F.path (J (xs (ns (ms n)))) t ω)
    · simpa only [H, indicator_of_notMem hω, norm_zero] using M.coe_nonneg
  · filter_upwards [hU,hCross,hNe] with ω hU hCross hNe
    let τ := scalarInteriorExit (F.path (J x)) l u T ω
    have hrobust : t < τ ∨ ∃ s ≤ t, F.path (J x) s ω < l ∨ u < F.path (J x) s ω := by
      rcases lt_or_gt_of_ne hNe with hlt | hgt
      · obtain ⟨s, _, hst, hs⟩ := hCross t (hlt.trans htT) hlt
        exact Or.inr ⟨s, hst.le, hs⟩
      · exact Or.inl hgt
    let Y := fun n => F.path (J (xs (ns (ms n))))
    have hDecision := scalarInteriorExit_survival_stable Y (F.path (J x)) l u htT ω
      (F.continuous_path (J x) ω) (fun n => F.continuous_path (J (xs (ns (ms n)))) ω)
      hU hrobust
    by_cases hω : ω ∈ F.strictSurvival (J x) l u t
    · have hEval : Tendsto (fun n => f (Y n t ω)) atTop (𝓝 (f (F.path (J x) t ω))) := by
        apply (hf.tendsto _).comp
        apply Metric.tendsto_atTop.mpr
        intro ε hε
        exact eventually_atTop.mp ((hU ε hε).mono fun n hn => hn t le_rfl)
      apply Tendsto.congr' _ (by simpa only [H, indicator_of_mem hω] using hEval)
      filter_upwards [hDecision] with n hn
      have hY : ω ∈ F.strictSurvival (J (xs (ns (ms n)))) l u t := hn.mpr hω
      exact (indicator_of_mem hY (fun ω => f (Y n t ω))).symm
    · have hZero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (H (J x) ω)) := by
        simpa only [H, indicator_of_notMem hω] using tendsto_const_nhds
      apply Tendsto.congr' _ hZero
      filter_upwards [hDecision] with n hn
      have hY : ω ∉ F.strictSurvival (J (xs (ns (ms n)))) l u t := fun h => hω (hn.mp h)
      exact (indicator_of_notMem hY (fun ω => f (Y n t ω))).symm

end InterlacingDiffusions.Stochastic.ScalarWeakLaw.FixedAnchorRawScalarFamily
