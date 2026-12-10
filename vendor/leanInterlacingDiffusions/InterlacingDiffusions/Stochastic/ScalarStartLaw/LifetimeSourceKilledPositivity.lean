module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactSourceKilledPositivity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetime
public import InterlacingDiffusions.Stochastic.InteriorLifetimeResolventLaw
public import Mathlib.MeasureTheory.Measure.Support

/-! Open support of the actual interior lifetime-killed scalar transition under (R). -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)

/-- One sufficiently large actual compact stage already charges the open
set. Passing to the strict interior lifetime preserves its positive mass. -/
theorem kernel_pos_of_isOpen
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) {t : ℝ≥0} (ht : 0 < t) {O : Set ℝ} (hO : IsOpen O)
    (hON : (O ∩ I).Nonempty) : 0 < F.kernel R (x,t) O := by
  obtain ⟨y,hy⟩ := hON
  obtain ⟨ny,hny⟩ := E.covers y hy.2
  obtain ⟨nt,hnt⟩ := scalarInteriorHorizon_covers t
  let nx := startingStage E x
  let n := max (max nx ny) nt
  have hx : x.val ∈ Ioo (E.lower n) (E.upper n) :=
    stage_inside ((le_max_left nx ny).trans (le_max_left _ _)) (mem_startingStage E x)
  have hy' : y ∈ Ioo (E.lower n) (E.upper n) :=
    stage_inside ((le_max_right nx ny).trans (le_max_left _ _)) hny
  have ht' : t < scalarInteriorHorizon n := hnt.trans_le (scalarInteriorHorizon_monotone (le_max_right _ _))
  have hPos : 0 < stageLaw E F.stages n (x,t) O := by
    rw [stageLaw, dite_eq_left hx]
    exact (F.stages n).kernel_pos_of_isOpen R (E.inside n) hnull ⟨x.val,hx⟩ ht ht' hO ⟨y,hy.1,hy'⟩
  rw [F.kernel_apply, killedLaw_eq_iSup_stageLaw E F.stages R x nx (mem_startingStage E x)
    (F.interior x) t hO.measurableSet]
  exact hPos.trans_le (le_iSup (fun n => stageLaw E F.stages n (x,t) O) n)

/-- The same open support statement for the ambient-real zero extension,
under the explicit hypothesis that its starting point is interior. -/
theorem realStartKernel_pos_of_isOpen
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {x : ℝ} (hx : x ∈ I) {t : ℝ≥0} (ht : 0 < t) {O : Set ℝ} (hO : IsOpen O)
    (hON : (O ∩ I).Nonempty) : 0 < F.realStartKernel R (x,t) O := by
  rw [F.realStartKernel_apply_of_mem R (x,t) hx]
  exact F.kernel_pos_of_isOpen R hnull ⟨x,hx⟩ ht hO hON

/-- The topological support of each positive-time killed marginal is exactly
the closure of the live interval. Any endpoint mass is excluded by killing. -/
theorem kernel_support_eq_closure
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) {t : ℝ≥0} (ht : 0 < t) : (F.kernel R (x,t)).support = closure I := by
  apply le_antisymm
  · apply Measure.support_subset_of_isClosed isClosed_closure
    exact ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr subset_closure)
      (F.kernel_compl_eq_zero R x t))
  · apply closure_minimal _ Measure.isClosed_support
    intro y hy
    rw [Measure.support_eq_forall_isOpen]
    intro O hOy hO
    exact F.kernel_pos_of_isOpen R hnull x ht hO ⟨y,hOy,hy⟩

/-- The discounted actual killed occupation has the same topological
support as every positive-time killed marginal. -/
theorem discountedOccupation_support_eq_closure
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) (rate : ℝ) :
    (scalarDiscountedLifetimeMeasure P (F.interior x).path (F.interior x).lifetime rate).support = closure I := by
  let μ := scalarDiscountedLifetimeMeasure P (F.interior x).path (F.interior x).lifetime rate
  let ν := scalarResolventTimeMeasure rate
  have hLaplace {A : Set ℝ} (hA : MeasurableSet A) :
      μ A = ∫⁻ t, F.kernel R (x,t.toNNReal) A ∂ν := by
    simpa only [μ,ν,F.kernel_apply] using (F.interior x).lifetime_resolvent_apply hA rate
  have hZero : μ Iᶜ = 0 := by
    rw [hLaplace R.isOpen.measurableSet.compl]
    simp only [F.kernel_compl_eq_zero R x,lintegral_zero]
  have hTime : 0 < ν (Ioo 0 1) := by
    have hm : Measurable (fun t => ENNReal.ofReal (Real.exp (-rate * t))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
    have hSup : support (fun t => ENNReal.ofReal (Real.exp (-rate * t))) = univ := by
      apply eq_univ_of_forall
      intro t
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    change 0 < scalarResolventTimeMeasure rate (Ioo (0 : ℝ) 1)
    rw [scalarResolventTimeMeasure,withDensity_apply _ measurableSet_Ioo,setLIntegral_pos_iff hm,
      hSup,univ_inter,Measure.restrict_apply measurableSet_Ioo]
    rw [inter_eq_left.mpr (fun _ ht => ht.1),Real.volume_Ioo]
    norm_num
  change μ.support = closure I
  apply le_antisymm
  · apply Measure.support_subset_of_isClosed isClosed_closure
    exact ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr subset_closure) hZero)
  · apply closure_minimal _ Measure.isClosed_support
    intro y hy
    rw [Measure.support_eq_forall_isOpen]
    intro O hOy hO
    rw [hLaplace hO.measurableSet]
    have hMeas : Measurable (fun t : ℝ => F.kernel R (x,t.toNNReal) O) :=
      (Measure.measurable_coe hO.measurableSet).comp ((F.kernel R).measurable.comp
        (measurable_const.prodMk continuous_real_toNNReal.measurable))
    apply (lintegral_pos_iff_support hMeas).mpr
    refine hTime.trans_le (measure_mono fun t ht => ?_)
    exact (F.kernel_pos_of_isOpen R hnull x (Real.toNNReal_pos.mpr ht.1) hO ⟨y,hOy,hy⟩).ne'

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
