module

public import InterlacingDiffusions.Analysis.LaplacePrimitive
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactKernelSemigroup

/-! The time-averaged actual compact action belongs to the range of the
discounted resolvent, before any fixed-time density is differentiated. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BoundedContinuousFunction Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ}
  (F : UncappedCompactScalarKernelFamily a b l u hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)

/-- The actual zero-extended compact semigroup on a test. -/
def kernelAction (t : ℝ≥0) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z, g z ∂extendStartKernel measurableSet_Ioo (F.kernel R hI) (y,t)

theorem kernelAction_eq_of_mem (t : ℝ≥0) (g : ℝ → ℝ) (y : Ioo l u) :
    F.kernelAction R hI t g y = ∫ z, g z ∂F.kernel R hI (y,t) := by
  rw [kernelAction, extendStartKernel_apply_of_mem measurableSet_Ioo _ _ y.property]

theorem kernelAction_measurable {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun p : ℝ × ℝ≥0 => F.kernelAction R hI p.2 g p.1) :=
  hg.stronglyMeasurable.integral_kernel.measurable

theorem kernelAction_norm_le (t : ℝ≥0) {g : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hG : ∀ z, ‖g z‖ ≤ M) (y : ℝ) : ‖F.kernelAction R hI t g y‖ ≤ M := by
  let μ := extendStartKernel measurableSet_Ioo (F.kernel R hI) (y,t)
  have hμ : μ univ ≤ 1 := extendStartKernel_mass_le_one measurableSet_Ioo _ (F.kernel_mass_le_one R hI) (y,t)
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  exact norm_integral_subprobability_le μ hμ hM hG

/-- Time integration of the actual killed action on a bounded continuous test. -/
def kernelTimeAverage (h : ℝ≥0) (f : ℝ →ᵇ ℝ) (y : ℝ) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (h : ℝ), F.kernelAction R hI r.toNNReal f y

theorem kernelTimeAverage_measurable (h : ℝ≥0) (f : ℝ →ᵇ ℝ) :
    Measurable (F.kernelTimeAverage R hI h f) := by
  let μ := volume.restrict (Ioc (0 : ℝ) (h : ℝ))
  exact ((F.kernelAction_measurable R hI f.continuous.measurable).comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))).stronglyMeasurable
      |>.integral_prod_right' (ν := μ) |>.measurable

theorem kernelTimeAverage_norm_le (h : ℝ≥0) (f : ℝ →ᵇ ℝ) (y : ℝ) :
    ‖F.kernelTimeAverage R hI h f y‖ ≤ (h : ℝ)*‖f‖ := by
  have hb := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Ioc (0 : ℝ) (h : ℝ))) (C := ‖f‖)
    (ae_of_all _ fun r => F.kernelAction_norm_le R hI r.toNNReal (norm_nonneg f) f.norm_coe_le_norm y)
  simpa only [kernelTimeAverage, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal h.coe_nonneg, mul_comm ‖f‖] using hb

private theorem timeInterval_shift_eq_primitive_sub {v : ℝ → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : ∀ q, ‖v q‖ ≤ M) {h r : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) :
    (∫ q in Ioc 0 h, v (q+r)) = (∫ q in Ioc 0 h, v q) +
      (∫ q in Ioc 0 r, v (q+h)) - (∫ q in Ioc 0 r, v q) := by
  have hi (a b : ℝ) : IntervalIntegrable v volume a b := by
    rw [intervalIntegrable_iff]
    let : IsFiniteMeasure (volume.restrict (uIoc a b)) := Real.isFiniteMeasure_restrict_Ioc _ _
    exact (integrable_const M).mono' hv.aestronglyMeasurable (ae_of_all _ hM)
  rw [← intervalIntegral.integral_of_le hh, ← intervalIntegral.integral_of_le hh,
    ← intervalIntegral.integral_of_le hr, ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right, zero_add, zero_add,
    add_comm r h]
  linarith only [intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r (h+r)),
    intervalIntegral.integral_add_adjacent_intervals (hi 0 h) (hi h (h+r))]

/-- One semigroup step on the finite time average is a difference of
primitives of actual time columns. -/
theorem kernelAction_timeAverage_eq_primitive_sub
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (h r : ℝ≥0) (f : ℝ →ᵇ ℝ) (x : Ioo l u) :
    F.kernelAction R hI r (F.kernelTimeAverage R hI h f) x =
      F.kernelTimeAverage R hI h f x +
      (∫ q in Ioc (0 : ℝ) (r : ℝ), F.kernelAction R hI (h+q.toNNReal) f x) -
      (∫ q in Ioc (0 : ℝ) (r : ℝ), F.kernelAction R hI q.toNNReal f x) := by
  let v (q : ℝ) := F.kernelAction R hI q.toNNReal f x
  have hv : Measurable v := (F.kernelAction_measurable R hI f.continuous.measurable).comp
    (measurable_const.prodMk measurable_real_toNNReal)
  have hvB (q : ℝ) : ‖v q‖ ≤ ‖f‖ :=
    F.kernelAction_norm_le R hI q.toNNReal (norm_nonneg f) f.norm_coe_le_norm x
  have hShift (s : ℝ≥0) (b : ℝ) (hb : 0 ≤ b) : (b + (s : ℝ)).toNNReal = s+b.toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (add_nonneg hb s.coe_nonneg), NNReal.coe_add, Real.coe_toNNReal _ hb]
    exact add_comm _ _
  have hLeft : (∫ q in Ioc (0 : ℝ) (h : ℝ), F.kernelAction R hI (r+q.toNNReal) f x) =
      ∫ q in Ioc (0 : ℝ) (h : ℝ), v (q+(r : ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro q hq
    exact congrArg (fun t => F.kernelAction R hI t f x) (hShift r q hq.1.le).symm
  have hRight : (∫ q in Ioc (0 : ℝ) (r : ℝ), v (q+(h : ℝ))) =
      ∫ q in Ioc (0 : ℝ) (r : ℝ), F.kernelAction R hI (h+q.toNNReal) f x := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro q hq
    exact congrArg (fun t => F.kernelAction R hI t f x) (hShift h q hq.1.le)
  have hFin := F.kernel_integral_shift R hI hnull x r (volume.restrict (Ioc 0 (h : ℝ))) f
  simp_rw [← F.kernelAction_eq_of_mem R hI _ _ x] at hFin
  change F.kernelAction R hI r (F.kernelTimeAverage R hI h f) x = _ at hFin
  rw [hFin, hLeft, timeInterval_shift_eq_primitive_sub hv hvB h.coe_nonneg r.coe_nonneg, hRight]
  rfl

/-- The actual averaged action is in the range of the actual discounted
kernel. The identity uses no time or space derivatives of its rows. -/
theorem kernelTimeAverage_eq_discounted_action
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (h : ℝ≥0) (f : ℝ →ᵇ ℝ) (x : Ioo l u) {rate : ℝ} (hRate : 0 < rate) :
    F.kernelTimeAverage R hI h f x = ∫ r,
      F.kernelAction R hI r.toNNReal (fun y => rate * F.kernelTimeAverage R hI h f y + f y -
        F.kernelAction R hI h f y) x ∂scalarResolventTimeMeasure rate := by
  let U := F.kernelTimeAverage R hI h f
  let v (r : ℝ) := F.kernelAction R hI r.toNNReal f x
  let vh (r : ℝ) := F.kernelAction R hI (h + r.toNNReal) f x
  let W (r : ℝ) := Real.exp (-rate*r)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hvm : Measurable v := (F.kernelAction_measurable R hI f.continuous.measurable).comp
    (measurable_const.prodMk measurable_real_toNNReal)
  have hvhm : Measurable vh := (F.kernelAction_measurable R hI f.continuous.measurable).comp
    (measurable_const.prodMk (measurable_const.add measurable_real_toNNReal))
  have hBnd (t : ℝ≥0) (y : ℝ) : ‖F.kernelAction R hI t f y‖ ≤ ‖f‖ :=
    F.kernelAction_norm_le R hI t (norm_nonneg f) f.norm_coe_le_norm y
  have hSemigroup (r : ℝ≥0) : F.kernelAction R hI r (F.kernelAction R hI h f) x =
      F.kernelAction R hI (h+r) f x := by
    have hc := F.kernel_integral_shift R hI hnull x r (Measure.dirac (h : ℝ)) f
    simp_rw [integral_dirac, Real.toNNReal_coe, ← F.kernelAction_eq_of_mem R hI _ _ x, add_comm r h] at hc
    exact hc
  have hLinearity (r : ℝ≥0) :
      F.kernelAction R hI r (fun y => rate*U y + f y - F.kernelAction R hI h f y) x =
        rate*F.kernelAction R hI r U x + F.kernelAction R hI r f x - F.kernelAction R hI (h+r) f x := by
    rw [← hSemigroup r]
    let κ := F.kernel R hI (x,r)
    let : IsFiniteKernel (F.kernel R hI) := F.kernel_finite R hI
    let : IsFiniteMeasure κ := inferInstanceAs (IsFiniteMeasure (F.kernel R hI (x,r)))
    have hU : Integrable U κ := (integrable_const ((h : ℝ)*‖f‖)).mono'
      (F.kernelTimeAverage_measurable R hI h f).aestronglyMeasurable
      (ae_of_all _ (F.kernelTimeAverage_norm_le R hI h f))
    have hF : Integrable (fun y => f y) κ := f.integrable κ
    have hH : Integrable (F.kernelAction R hI h f) κ := (integrable_const ‖f‖).mono'
      ((F.kernelAction_measurable R hI f.continuous.measurable).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ae_of_all _ (hBnd h))
    simp_rw [F.kernelAction_eq_of_mem R hI r _ x]
    change (∫ y, rate * U y + f y - F.kernelAction R hI h f y ∂κ) = _
    have hsub := integral_sub ((hU.const_mul rate).add hF) hH
    have hadd := integral_add (hU.const_mul rate) hF
    simp only [Pi.add_apply] at hsub hadd
    rw [hsub, hadd, integral_const_mul]
  let primitive (g : ℝ → ℝ) (r : ℝ) := ∫ q in Ioc 0 r, g q
  have hPrimitive (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      F.kernelAction R hI r.toNNReal U x = U x + primitive vh r - primitive v r := by
    have hq := F.kernelAction_timeAverage_eq_primitive_sub R hI hnull h r.toNNReal f x
    simpa only [Real.coe_toNNReal _ (le_of_lt hr)] using hq
  have hW : Integrable W μ := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hRate) 0
  have hConst : rate * (∫ r, W r * U x ∂μ) = U x := by
    simp only [integral_mul_const, W, μ, integral_exp_mul_Ioi (neg_lt_zero.mpr hRate), mul_zero,
      Real.exp_zero, neg_div_neg_eq]
    field_simp
  have hV := laplace_primitive_of_bounded hvm (fun r => hBnd r.toNNReal x) hRate
  have hVH := laplace_primitive_of_bounded hvhm (fun r => hBnd (h+r.toNNReal) x) hRate
  have hiV : Integrable (fun r => W r * v r) μ :=
    hW.mul_bdd hvm.aestronglyMeasurable (ae_of_all _ fun r => hBnd r.toNNReal x)
  have hiVH : Integrable (fun r => W r * vh r) μ :=
    hW.mul_bdd hvhm.aestronglyMeasurable (ae_of_all _ fun r => hBnd (h+r.toNNReal) x)
  have hi₀ : Integrable (fun r => W r * U x) μ := hW.mul_const _
  have hi₁ : Integrable (fun r => W r * primitive vh r) μ := hVH.1
  have hi₂ : Integrable (fun r => W r * primitive v r) μ := hV.1
  rw [integral_scalarResolventTimeMeasure]
  symm
  calc
    _ = ∫ r, rate * (W r * U x + W r * primitive vh r - W r * primitive v r) +
        W r * v r - W r * vh r ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change W r * F.kernelAction R hI r.toNNReal _ x = _
      rw [hLinearity, hPrimitive r hr]
      change W r * (rate * (U x + primitive vh r - primitive v r) + v r - vh r) = _
      ring
    _ = _ := by
      have hSub₂ := integral_sub ((((hi₀.add hi₁).sub hi₂).const_mul rate).add hiV) hiVH
      have hAdd₂ := integral_add (((hi₀.add hi₁).sub hi₂).const_mul rate) hiV
      have hSub₁ := integral_sub (hi₀.add hi₁) hi₂
      have hAdd₁ := integral_add hi₀ hi₁
      simp only [Pi.add_apply, Pi.sub_apply] at hSub₂ hAdd₂ hSub₁ hAdd₁
      rw [hSub₂, hAdd₂, integral_const_mul, hSub₁, hAdd₁]
      change rate * ((∫ r, W r * U x ∂μ) + (∫ r, W r * primitive vh r ∂μ) -
        (∫ r, W r * primitive v r ∂μ)) + (∫ r, W r * v r ∂μ) - (∫ r, W r * vh r ∂μ) = U x
      have hV' : rate * (∫ r, W r * primitive v r ∂μ) = ∫ r, W r * v r ∂μ := hV.2
      have hVH' : rate * (∫ r, W r * primitive vh r ∂μ) = ∫ r, W r * vh r ∂μ := hVH.2
      linarith only [hConst, hV', hVH']

end InterlacingDiffusions.Stochastic.ScalarStartLaw.UncappedCompactScalarKernelFamily
