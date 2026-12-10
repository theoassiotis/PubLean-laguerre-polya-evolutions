module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorFellerKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactKernelTimeAverage

/-! An actual compact time-averaged test has two classical spatial
derivatives and satisfies the source generator identity. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BoundedContinuousFunction Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ}
  (F : UncappedCompactScalarKernelFamily a b l u hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)

theorem kernelAction_eq_zero (t : ℝ≥0) (g : ℝ → ℝ) {y : ℝ} (hy : y ∉ Ioo l u) :
    F.kernelAction R hI t g y = 0 := by
  rw [kernelAction, extendStartKernel_apply_of_notMem measurableSet_Ioo _ _ hy, integral_zero_measure]

/-- The positive-time actual uncapped action on a bounded continuous test
extends continuously by zero at and beyond the compact boundary. -/
theorem continuous_kernelAction
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {A C c : ℝ} (hAl : A < l) (hlu : l < u) (huC : u < C) (hSeg : Icc A C ⊆ I) (hc : c ∈ I)
    {t : ℝ≥0} (ht : 0 < t) (f : ℝ →ᵇ ℝ) : Continuous (F.kernelAction R hI t f) := by
  obtain ⟨n, hn⟩ := scalarInteriorHorizon_covers t
  have hStage (y : Icc l u) : F.kernelAction R hI t f y = ∫ z, f z ∂(F n).zeroExtension y.val t := by
    by_cases hy : y.val ∈ Ioo l u
    · have he := F.kernelAction_eq_of_mem R hI t f (⟨y.val,hy⟩ : Ioo l u)
      rw [he, F.kernel_eq_stage_of_lt R hI ⟨y.val,hy⟩ t n hn,
        CompactScalarKernelFamily.zeroExtension, dite_eq_left hy]
    · rw [F.kernelAction_eq_zero R hI t f hy, CompactScalarKernelFamily.zeroExtension,
        dite_eq_right hy, integral_zero_measure]
  have hClosed : Continuous (fun y : Icc l u => F.kernelAction R hI t f y) := by
    simp_rw [hStage]
    exact (F n).continuous_integral_zeroExtension hnull R hSeg hc hAl hlu huC ht hn f
      f.continuous ‖f‖₊ f.norm_coe_le_norm
  let π (y : ℝ) : Icc l u := ⟨min (max l y) u, le_min (le_max_left _ _) hlu.le, min_le_right _ _⟩
  have hπ : Continuous π := ((continuous_const.max continuous_id).min continuous_const).subtype_mk _
  have he (y : ℝ) : F.kernelAction R hI t f y = F.kernelAction R hI t f (π y) := by
    by_cases hl : y < l
    · have hp : (π y).val = l := by simp only [π, max_eq_left hl.le, min_eq_left hlu.le]
      rw [hp, F.kernelAction_eq_zero R hI t f (fun hy => (not_lt_of_ge hl.le) hy.1),
        F.kernelAction_eq_zero R hI t f (fun hy => (lt_irrefl l) hy.1)]
    by_cases hu : u < y
    · have hp : (π y).val = u := min_eq_right (hu.le.trans (le_max_right _ _))
      rw [hp, F.kernelAction_eq_zero R hI t f (fun hy => (not_lt_of_ge hu.le) hy.2),
        F.kernelAction_eq_zero R hI t f (fun hy => (lt_irrefl u) hy.2)]
    · have hp : (π y).val = y := by
        simp only [π, max_eq_right (le_of_not_gt hl), min_eq_left (le_of_not_gt hu)]
      rw [hp]
  exact (hClosed.comp hπ).congr (fun y => (he y).symm)

/-- Actual finite-time averages are continuous on the zero-extended
compact state space. The time integral needs continuity only at positive times. -/
theorem continuous_kernelTimeAverage
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {A C c : ℝ} (hAl : A < l) (hlu : l < u) (huC : u < C) (hSeg : Icc A C ⊆ I) (hc : c ∈ I)
    (h : ℝ≥0) (f : ℝ →ᵇ ℝ) : Continuous (F.kernelTimeAverage R hI h f) := by
  unfold kernelTimeAverage
  refine continuous_of_dominated (bound := fun _ => ‖f‖) (fun y => ?_) (fun y => ?_)
    (integrable_const ‖f‖) ?_
  · exact ((F.kernelAction_measurable R hI f.continuous.measurable).comp
      (measurable_const.prodMk measurable_real_toNNReal)).aestronglyMeasurable
  · exact ae_of_all _ fun r => F.kernelAction_norm_le R hI r.toNNReal (norm_nonneg f) f.norm_coe_le_norm y
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    exact F.continuous_kernelAction R hI hnull hAl hlu huC hSeg hc (Real.toNNReal_pos.mpr hr.1) f

/-- The actual compact time average is a classical Dirichlet solution in the
starting point. Its generator equals `P_h f - f` throughout the open compact
interval. This proves spatial regularity of the averaged tests for every
positive averaging time, without assuming a differentiable heat kernel. -/
theorem kernelTimeAverage_contDiffOn_generator
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {A C c : ℝ} (hAl : A < l) (hlu : l < u) (huC : u < C) (hSeg : Icc A C ⊆ I) (hc : c ∈ I)
    {h : ℝ≥0} (hh : 0 < h) (f : ℝ →ᵇ ℝ) :
    ContDiffOn ℝ 2 (F.kernelTimeAverage R hI h f) (Ioo l u) ∧
      (∀ y ∈ Ioo l u, scalarDiffusionGenerator a b (F.kernelTimeAverage R hI h f) y =
        F.kernelAction R hI h f y - f y) ∧
      F.kernelTimeAverage R hI h f l = 0 ∧ F.kernelTimeAverage R hI h f u = 0 := by
  let U := F.kernelTimeAverage R hI h f
  let H := F.kernelAction R hI h f
  let g (y : ℝ) := U y + f y - H y
  let M := (h : ℝ)*‖f‖+‖f‖+‖f‖
  have hg : Continuous g :=
    ((F.continuous_kernelTimeAverage R hI hnull hAl hlu huC hSeg hc h f).add f.continuous).sub
      (F.continuous_kernelAction R hI hnull hAl hlu huC hSeg hc hh f)
  have hb (y : ℝ) : ‖g y‖ ≤ M :=
    (norm_sub_le _ _).trans <| add_le_add
      ((norm_add_le _ _).trans (add_le_add (F.kernelTimeAverage_norm_le R hI h f y) (f.norm_coe_le_norm y)))
      (F.kernelAction_norm_le R hI h (norm_nonneg f) f.norm_coe_le_norm y)
  let G : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ (M+M)
    (fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (hb x) (hb y)))
  have hRate : (0 : ℝ) < 1 := by norm_num
  let V := R.compactDirichletResolvent hAl hlu huC hSeg hRate G G.continuous.continuousOn
  have he : EqOn U V (Ioo l u) := by
    intro y hy
    let x : Ioo l u := ⟨y,hy⟩
    have hAvg := F.kernelTimeAverage_eq_discounted_action R hI hnull h f x hRate
    simp only [one_mul] at hAvg
    have hRes := F.kernel_timeIntegral_eq_compactDirichletResolvent R hI x hAl huC hSeg hRate G
    simp_rw [← F.kernelAction_eq_of_mem R hI _ _ x] at hRes
    exact hAvg.trans hRes
  obtain ⟨hV, hGen, _, _⟩ := R.compactDirichletResolvent_spec hAl hlu huC hSeg hRate G G.continuous.continuousOn
  have hsub : Ioo l u ⊆ Ioo A C := fun _ hy => ⟨hAl.trans hy.1,hy.2.trans huC⟩
  refine ⟨(hV.mono hsub).congr he, ?_, ?_, ?_⟩
  · intro y hy
    have hev : U =ᶠ[𝓝 y] V := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact he hz
    have hEq := hGen y (Ioo_subset_Icc_self hy)
    change 1 * V y - scalarDiffusionGenerator a b V y = U y + f y - H y at hEq
    change scalarDiffusionGenerator a b U y = H y - f y
    unfold scalarDiffusionGenerator
    rw [hev.deriv_eq, hev.deriv.deriv_eq, ← scalarDiffusionGenerator]
    linarith only [hEq, he hy]
  · simp only [kernelTimeAverage, F.kernelAction_eq_zero R hI _ _ (fun hy => lt_irrefl l hy.1), integral_zero]
  · simp only [kernelTimeAverage, F.kernelAction_eq_zero R hI _ _ (fun hy => lt_irrefl u hy.2), integral_zero]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactScalarKernelFamily
