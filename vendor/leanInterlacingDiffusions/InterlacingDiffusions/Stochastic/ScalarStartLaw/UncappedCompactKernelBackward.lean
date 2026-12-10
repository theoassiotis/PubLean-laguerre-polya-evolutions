module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactKernelTimeContinuity

/-! The actual compact semigroup satisfies the classical backward equation
on the range of its positive-discount resolvent. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BoundedContinuousFunction Topology Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ}
  (F : UncappedCompactScalarKernelFamily a b l u hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)

/-- The positive-discount time integral of the actual compact killed action. -/
def kernelDiscountedAction (rate : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ r, F.kernelAction R hI r.toNNReal g x ∂scalarResolventTimeMeasure rate

/-- The actual compact semigroup commutes with its discounted action. -/
theorem kernelAction_discounted_commute
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (t : ℝ≥0) (x : Ioo l u) {rate : ℝ} (hRate : 0 < rate) (f : ℝ →ᵇ ℝ) :
    F.kernelAction R hI t (F.kernelDiscountedAction R hI rate f) x =
      F.kernelDiscountedAction R hI rate (F.kernelAction R hI t f) x := by
  have hShift := F.kernel_timeIntegral_shift R hI hnull x t hRate f
  simp_rw [← F.kernelAction_eq_of_mem R hI _ _ x] at hShift
  change F.kernelAction R hI t (F.kernelDiscountedAction R hI rate f) x = _ at hShift
  rw [hShift, kernelDiscountedAction]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    have he := F.kernel_integral_shift R hI hnull x r.toNNReal (Measure.dirac (t : ℝ)) f
    simp_rw [integral_dirac, Real.toNNReal_coe, ← F.kernelAction_eq_of_mem R hI _ _ x,
      add_comm r.toNNReal t] at he
    exact he.symm

/-- The time derivative of the actual resolvent-smoothed compact action is
`rate * P_t R_rate f - P_t f` at each positive observation. -/
theorem kernelAction_discounted_hasDerivAt
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {A C c : ℝ} (hAl : A < l) (huC : u < C) (hSeg : Icc A C ⊆ I) (hc : c ∈ I)
    (x : Ioo l u) {t rate : ℝ} (ht : 0 < t) (hRate : 0 < rate) (f : ℝ →ᵇ ℝ) :
    HasDerivAt (fun r : ℝ => F.kernelAction R hI r.toNNReal (F.kernelDiscountedAction R hI rate f) x)
      (rate * F.kernelAction R hI t.toNNReal (F.kernelDiscountedAction R hI rate f) x -
        F.kernelAction R hI t.toNNReal f x) t := by
  let v (r : ℝ) := F.kernelAction R hI r.toNNReal f x
  let w (r : ℝ) := Real.exp (-rate*r) * v r
  let U (r : ℝ) := F.kernelAction R hI r.toNNReal (F.kernelDiscountedAction R hI rate f) x
  have hv : Measurable v := (F.kernelAction_measurable R hI f.continuous.measurable).comp
    (measurable_const.prodMk measurable_real_toNNReal)
  have hw : Measurable w := (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_id)).mul hv
  have hh : ContinuousAt w t := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
    (F.continuousAt_kernelAction_time R hI hnull hAl huC hSeg hc x ht f)
  have hi : IntegrableOn w (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hRate) 0).mul_bdd hv.aestronglyMeasurable
      (ae_of_all _ fun q => F.kernelAction_norm_le R hI q.toNNReal (norm_nonneg f) f.norm_coe_le_norm x)
  have hIoc (r : ℝ) : IntegrableOn w (Ioc 0 r) := hi.mono_set (fun _ hs => hs.1)
  have hi' : IntervalIntegrable w volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (hIoc t)
  let J (r : ℝ) := ∫ q in Ioi r, w q
  let Q (r : ℝ) := ∫ q in 0..r, w q
  have hQ : HasDerivAt Q (w t) t :=
    intervalIntegral.integral_hasDerivAt_right hi' hw.stronglyMeasurable.stronglyMeasurableAtFilter hh
  have hSplit (r : ℝ) (hr : 0 ≤ r) : J r = J 0 - Q r := by
    have hDisj : Disjoint (Ioc (0:ℝ) r) (Ioi r) := Set.disjoint_left.mpr
      (fun _ hleft hright => (not_lt_of_ge hleft.2) hright)
    have hSub : Ioi r ⊆ Ioi (0:ℝ) := fun _ hs => hr.trans_lt hs
    have hUnion := setIntegral_union hDisj measurableSet_Ioi (hIoc r) (hi.mono_set hSub)
    rw [Ioc_union_Ioi_eq_Ioi hr, ← intervalIntegral.integral_of_le hr] at hUnion
    change J 0 = Q r + J r at hUnion
    linarith only [hUnion]
  have hU : U =ᶠ[𝓝 t] (fun r => Real.exp (rate*r) * (J 0 - Q r)) := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    have he := F.kernel_timeIntegral_shift_eq_exponential_tail R hI hnull x r.toNNReal hRate f
    simp_rw [← F.kernelAction_eq_of_mem R hI _ _ x, Real.coe_toNNReal _ hr0] at he
    change U r = Real.exp (rate*r) * J r at he
    exact he.trans (congrArg (Real.exp (rate*r) * ·) (hSplit r hr0))
  have hExp : HasDerivAt (fun r => Real.exp (rate*r)) (rate * Real.exp (rate*t)) t := by
    simpa only [id_eq, one_mul, mul_one, mul_comm rate] using ((hasDerivAt_id t).const_mul rate).exp
  have hDiff := (hExp.mul ((hasDerivAt_const t (J 0)).sub hQ)).congr_of_eventuallyEq hU
  have hEq : Real.exp (rate*t) * Real.exp (-rate*t) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  change HasDerivAt U (rate * U t - v t) t
  convert hDiff using 1
  rw [hU.eq_of_nhds]
  change rate * (Real.exp (rate*t) * (J 0-Q t)) - v t =
    rate*Real.exp (rate*t)*(J 0-Q t) + Real.exp (rate*t)*(0-(Real.exp (-rate*t)*v t))
  rw [zero_sub, mul_neg, ← mul_assoc (Real.exp (rate*t)), hEq, one_mul]
  ring

/-- For every positive time, the actual compact action on the range of the
resolvent has the classical interior spatial generator and time derivative. -/
theorem kernelAction_discounted_backward
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {A C c : ℝ} (hAl : A < l) (hlu : l < u) (huC : u < C) (hSeg : Icc A C ⊆ I) (hc : c ∈ I)
    {t rate : ℝ} (ht : 0 < t) (hRate : 0 < rate) (f : ℝ →ᵇ ℝ) :
    ContDiffOn ℝ 2 (F.kernelAction R hI t.toNNReal (F.kernelDiscountedAction R hI rate f)) (Ioo l u) ∧
      ∀ x ∈ Ioo l u,
        HasDerivAt (fun r : ℝ => F.kernelAction R hI r.toNNReal (F.kernelDiscountedAction R hI rate f) x)
          (scalarDiffusionGenerator a b
            (F.kernelAction R hI t.toNNReal (F.kernelDiscountedAction R hI rate f)) x) t := by
  let U := F.kernelAction R hI t.toNNReal (F.kernelDiscountedAction R hI rate f)
  let g := F.kernelAction R hI t.toNNReal f
  have hg : Continuous g := F.continuous_kernelAction R hI hnull hAl hlu huC hSeg hc
    (Real.toNNReal_pos.mpr ht) f
  have hb (y : ℝ) : ‖g y‖ ≤ ‖f‖ :=
    F.kernelAction_norm_le R hI t.toNNReal (norm_nonneg f) f.norm_coe_le_norm y
  let G : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ (‖f‖+‖f‖)
    (fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (hb x) (hb y)))
  let V := R.compactDirichletResolvent hAl hlu huC hSeg hRate G G.continuous.continuousOn
  have he : EqOn U V (Ioo l u) := by
    intro y hy
    let x : Ioo l u := ⟨y,hy⟩
    have hComm := F.kernelAction_discounted_commute R hI hnull t.toNNReal x hRate f
    have hRes := F.kernel_timeIntegral_eq_compactDirichletResolvent R hI x hAl huC hSeg hRate G
    simp_rw [← F.kernelAction_eq_of_mem R hI _ _ x] at hRes
    exact hComm.trans hRes
  obtain ⟨hV,hGen,_,_⟩ := R.compactDirichletResolvent_spec hAl hlu huC hSeg hRate G G.continuous.continuousOn
  have hSub : Ioo l u ⊆ Ioo A C := fun _ hy => ⟨hAl.trans hy.1,hy.2.trans huC⟩
  refine ⟨(hV.mono hSub).congr he, ?_⟩
  intro y hy
  have hev : U =ᶠ[𝓝 y] V := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact he hz
  have hOp : scalarDiffusionGenerator a b U y = rate * U y - g y := by
    have hEq := hGen y (Ioo_subset_Icc_self hy)
    change rate * V y - scalarDiffusionGenerator a b V y = g y at hEq
    unfold scalarDiffusionGenerator
    rw [hev.deriv_eq, hev.deriv.deriv_eq, ← scalarDiffusionGenerator]
    rw [he hy]
    linarith only [hEq]
  change HasDerivAt _ (scalarDiffusionGenerator a b U y) t
  rw [hOp]
  exact F.kernelAction_discounted_hasDerivAt R hI hnull hAl huC hSeg hc ⟨y,hy⟩ ht hRate f

end InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactScalarKernelFamily
