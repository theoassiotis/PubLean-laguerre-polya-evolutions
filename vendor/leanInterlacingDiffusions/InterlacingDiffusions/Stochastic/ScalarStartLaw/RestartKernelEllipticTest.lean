module

public import InterlacingDiffusions.Analysis.ScalarDirichletGreen
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeDynkinData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedReferenceApproximation

/-! The interior scalar operator has compactly supported Poisson tests for
continuous forcing with zero speed and scale-speed moments. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology Interval ENNReal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {c k l r : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hr : r ∈ I)

include R hc hk hl hr

private theorem speedIntegral_eq_zero_outside {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (hS : Function.support f ⊆ Ioo l r) (hM : scalarSpeedIntegral a b c k l f r = 0)
    {x : ℝ} (hx : x ∈ I) (hOutside : x ∉ Ioo l r) : scalarSpeedIntegral a b c k l f x = 0 := by
  have hcF := (R.speedDensity_continuousOn hc hk).mul hf
  rcases not_and_or.mp (show ¬(l < x ∧ x < r) from hOutside) with hLeft | hRight
  · have hxL := le_of_not_gt hLeft
    unfold scalarSpeedIntegral
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_ge hxL] at hy
    change scalarSpeedDensity a b c k y * f y = 0
    rw [show f y = 0 from notMem_support.mp fun hh => (not_lt_of_ge hy.2) (hS hh).1, mul_zero]
  · have hRx := le_of_not_gt hRight
    have hi₁ : IntervalIntegrable (fun y => scalarSpeedDensity a b c k y * f y) volume l r :=
      (hcF.mono (R.ordConnected.uIcc_subset hl hr)).intervalIntegrable
    have hi₂ : IntervalIntegrable (fun y => scalarSpeedDensity a b c k y * f y) volume r x :=
      (hcF.mono (R.ordConnected.uIcc_subset hr hx)).intervalIntegrable
    have hTail : (∫ y in r..x, scalarSpeedDensity a b c k y * f y) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hRx] at hy
      change scalarSpeedDensity a b c k y * f y = 0
      rw [show f y = 0 from notMem_support.mp fun hh => (not_lt_of_ge hy.1) (hS hh).2, mul_zero]
    unfold scalarSpeedIntegral at hM ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,hM,hTail,add_zero]

/-- The zero first two scale moments remove both value and flux tails of the
Poisson solution. Zero extension produces a genuine global compact C² test. -/
theorem exists_compactSupport_scalarPoisson_of_zero_moments
    {q : ℝ → ℝ} (hq : ContinuousOn q I) (hS : Function.support q ⊆ Ioo l r)
    (hA : scalarSpeedIntegral a b c k l q r = 0)
    (hB : scalarSpeedIntegral a b c k l (fun x => scalarRelativeScale a b c k l x * q x) r = 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ tsupport f ⊆ Icc l r ∧
      ∀ x ∈ I, scalarDiffusionGenerator a b f x = q x := by
  classical
  let v := scalarDirichletPotential a b c k l r q
  let p := scalarRelativeScale a b c k l
  let f (x : ℝ) := if x ∈ I then -v x else 0
  have hqP : ContinuousOn (fun x => p x * q x) I := (R.relativeScale_continuousOn hc).mul hq
  have hqPS : Function.support (fun x => p x * q x) ⊆ Ioo l r := by
    intro x hx
    apply hS
    intro h
    exact hx (by simp [h])
  have hv0 (x : ℝ) (hx : x ∈ I) (hOutside : x ∉ Ioo l r) : v x = 0 := by
    have h₁ := speedIntegral_eq_zero_outside R hc hk hl hr hq hS hA hx hOutside
    have h₂ := speedIntegral_eq_zero_outside R hc hk hl hr hqP hqPS hB hx hOutside
    simp only [v, p, scalarDirichletPotential, hA,hB,h₁,h₂,zero_div,sub_zero,mul_zero,add_zero]
  have hfS : Function.support f ⊆ Icc l r := by
    intro x hx
    by_contra h
    apply hx
    by_cases hxI : x ∈ I
    · rw [show f x = -v x from ite_eq_left hxI, hv0 x hxI (fun hi => h (Ioo_subset_Icc_self hi)), neg_zero]
    · exact ite_eq_right hxI
  have htS : tsupport f ⊆ Icc l r := closure_minimal hfS isClosed_Icc
  have hvD : ContDiffOn ℝ 2 v I := R.dirichletPotential_contDiffOn hq hc hk hl
  have hfLoc (x : ℝ) (hx : x ∈ I) : f =ᶠ[𝓝 x] (fun y => -v y) := by
    filter_upwards [R.isOpen.mem_nhds hx] with y hy
    exact ite_eq_left hy
  refine ⟨f, ?_, isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) htS, htS, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ I
    · exact ((hvD.contDiffAt (R.isOpen.mem_nhds hx)).neg).congr_of_eventuallyEq (hfLoc x hx)
    · apply contDiffAt_const.congr_of_eventuallyEq
      have hx' : x ∉ Icc l r := fun h => hx ((R.ordConnected.out hl hr) h)
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx'] with y hy
      exact image_eq_zero_of_notMem_tsupport (fun h => hy (htS h))
  · intro x hx
    have hEq := hfLoc x hx
    have hg := R.dirichletPotential_generator (r := r) hq hc hk hl hx
    have hDer : deriv f x = -deriv v x := by
      rw [hEq.deriv_eq,deriv.fun_neg]
    have hDer₂ : deriv (deriv f) x = -deriv (deriv v) x := by
      rw [hEq.deriv.deriv_eq,deriv.fun_neg',deriv.fun_neg]
    unfold scalarDiffusionGenerator at hg ⊢
    rw [hDer,hDer₂]
    linarith only [hg,mul_neg (a x) (deriv (deriv v) x),mul_neg (b x) (deriv v x)]

/-- A speed integral of a function carried by a compact interior segment
is the Lebesgue integral with its exact speed weight on that segment. -/
theorem integral_scalarSpeedMeasure_eq_interval {f : ℝ → ℝ}
    (hlr : l ≤ r) (hS : Function.support f ⊆ Icc l r) :
    (∫ x, f x ∂scalarSpeedMeasure a b I c k) = ∫ x in l..r, scalarSpeedDensity a b c k x * f x := by
  unfold scalarSpeedMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (scalarSpeedWeight_measurable R hc hk).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le hlr,
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (ENNReal.ofReal (scalarSpeedWeight a b I c k x)).toReal * f x =
      (Icc l r).indicator (fun y => scalarSpeedDensity a b c k y * f y) x
    rw [ENNReal.toReal_ofReal (scalarSpeedWeight_nonneg R hk x)]
    by_cases hx : x ∈ Icc l r
    · rw [indicator_of_mem hx,scalarSpeedWeight,indicator_of_mem ((R.ordConnected.out hl hr) hx)]
    · have h : f x = 0 := notMem_support.mp (fun hh => hx (hS hh))
      rw [indicator_of_notMem hx,h,mul_zero]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
