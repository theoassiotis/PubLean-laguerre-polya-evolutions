module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactKernelGenerator

/-! Time continuity of the actual compact killed action at positive times. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BoundedContinuousFunction Topology
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ}
  (F : UncappedCompactScalarKernelFamily a b l u hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)

/-- A deterministic positive observation is almost surely distinct from
the compact exit. The actual killed action on a bounded continuous test
is consequently continuous in the time variable at that observation. -/
theorem continuousAt_kernelAction_time
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {A C c : ℝ} (hAl : A < l) (huC : u < C) (hSeg : Icc A C ⊆ I) (hc : c ∈ I)
    (x : Ioo l u) {t : ℝ} (ht : 0 < t) (f : ℝ →ᵇ ℝ) :
    ContinuousAt (fun s : ℝ => F.kernelAction R hI s.toNNReal f x) t := by
  have hlu := x.property.1.trans x.property.2
  obtain ⟨G⟩ := exists_fixedAnchor_rawScalarFamily hB ℱ hBa hind hnull R A C c
    (hAl.trans (hlu.trans huC)) hc hSeg
  let j : Ioo A C := ⟨x, hAl.trans x.property.1, x.property.2.trans huC⟩
  obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers t.toNNReal
  let T := scalarInteriorHorizon n
  let τ := scalarInteriorExit (G.path j) l u T
  let V (s : ℝ) : Set Ω := {ω | s.toNNReal < τ ω}
  let Y (s : ℝ) := (V s).indicator (fun ω => f (G.path j s.toNNReal ω))
  have hT : 0 < T := scalarInteriorHorizon_pos n
  obtain ⟨S,hSX,N,hN⟩ := G.stopped j l u hAl x.property.1 x.property.2 huC T hT
  have hV (s : ℝ) : MeasurableSet (V s) := by
    apply ℱ.le s.toNNReal
    simpa only [V, τ, WithTop.coe_le_coe, compl_ofPred, not_le] using
      ((scalarInteriorExit_isStoppingTime ℱ (G.path j) l u T
        (G.adapted j) (G.continuous_path j) s.toNNReal).compl)
  have hY (s : ℝ) (hs : s.toNNReal < T) :
      F.kernelAction R hI s.toNNReal f x = ∫ ω, Y s ω ∂P := by
    rw [F.kernelAction_eq_of_mem R hI _ _ x, F.kernel_eq_stage_of_lt R hI x _ n hs,
      CompactScalarKernelFamily.kernel_apply,
      regular_bounded_stopped_killedLaw_eq hB hB ℱ ℱ hBa hBa hind hind hnull hnull
        R A l x.val u C hAl x.property.1 x.property.2 huC hSeg T hT ((F n).stopped x)
        S ((F n).cap x) N ((F n).bounded x) hN s.toNNReal]
    rw [ScalarStoppedPrefixSDE.killedLaw, hSX,
      integral_map (((G.adapted j s.toNNReal).mono (ℱ.le _)).measurable.aemeasurable)
        f.continuous.aestronglyMeasurable,
      ← integral_indicator (hV s)]
  have hm (s : ℝ) : AEStronglyMeasurable (Y s) P :=
    ((f.continuous.measurable.comp ((G.adapted j s.toNNReal).mono (ℱ.le _)).measurable).indicator
      (hV s)).aestronglyMeasurable
  have hBound (s : ℝ) (ω : Ω) : ‖Y s ω‖ ≤ ‖f‖ := by
    by_cases hω : ω ∈ V s
    · simpa only [Y, indicator_of_mem hω] using f.norm_coe_le_norm (G.path j s.toNNReal ω)
    · simp only [Y, indicator_of_notMem hω, norm_zero, norm_nonneg]
  have hNe := G.ae_exit_ne_observation R hSeg hAl huC j
    (Ioo_subset_Icc_self x.property) (Real.toNNReal_pos.mpr ht) hn
  have hPath : ∀ᵐ ω ∂P, ContinuousAt (fun s => Y s ω) t := by
    filter_upwards [hNe] with ω hNeω
    change τ ω ≠ t.toNNReal at hNeω
    rcases lt_or_gt_of_ne hNeω with hdead | hlive
    · have hev : (fun s => Y s ω) =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_real_toNNReal).mem_nhds hdead] with s hs
        exact indicator_of_notMem (show ω ∉ V s from not_lt_of_ge hs.le) _
      exact continuousAt_const.congr_of_eventuallyEq hev
    · have heu : (fun s => Y s ω) =ᶠ[𝓝 t] (fun s => f (G.path j s.toNNReal ω)) := by
        filter_upwards [(isOpen_lt continuous_real_toNNReal continuous_const).mem_nhds hlive] with s hs
        exact indicator_of_mem (show ω ∈ V s from hs) _
      exact (f.continuous.comp ((G.continuous_path j ω).comp continuous_real_toNNReal)).continuousAt
        |>.congr_of_eventuallyEq heu
  have hC : ContinuousAt (fun s => ∫ ω, Y s ω ∂P) t :=
    continuousAt_of_dominated (bound := fun _ => ‖f‖) (Eventually.of_forall hm)
      (Eventually.of_forall fun s => ae_of_all _ (hBound s)) (integrable_const _) hPath
  apply hC.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_real_toNNReal continuous_const).mem_nhds hn] with s hs
  exact hY s hs

end InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactScalarKernelFamily
