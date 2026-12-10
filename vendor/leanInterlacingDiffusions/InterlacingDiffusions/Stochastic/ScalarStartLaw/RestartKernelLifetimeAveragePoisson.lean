module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeHeatAverage
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelWeakElliptic

/-! The actual positive-time time average solves the classical interior
Poisson equation with the difference of its two time rows as forcing. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- Each positive-time actual row applied to a bounded Borel test is
continuous in the interior start. -/
theorem continuousOn_integral_realTimeKernel_bounded
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    {t : ℝ≥0} (ht : 0 < t) (g : ℝ → ℝ) (hg : Measurable g)
    (C : ℝ) (hG : ∀ y, ‖g y‖ ≤ C) :
    ContinuousOn (fun x => ∫ y, g y ∂F.realTimeKernel R t x) I := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_continuousAt.mpr
  intro x
  have he (z : I) : F.realTimeKernel R t z.val = F.kernel R (z,t) :=
    F.realStartKernel_apply_of_mem R (z.val,t) z.property
  have hm : ContinuousAt (fun z : I => (z,t)) x := continuous_id.continuousAt.prodMk continuousAt_const
  have hh := (F.continuousAt_integral_kernel_bounded R hNull x ht g hg C hG).tendsto.comp hm.tendsto
  change ContinuousAt (fun z : I => ∫ y, g y ∂F.realTimeKernel R t z.val) x
  simpa only [he, Function.comp_def, ContinuousAt] using hh

/-- For every bounded Borel test, the actual average from `s` to `t` is
classically C² in the interior start and its scalar generator equals the
difference between the two actual time slices. -/
theorem timeAverage_realTimeKernel_poisson
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C)
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) :
    let u (r : ℝ≥0) (x : ℝ) := ∫ y, g y ∂F.realTimeKernel R r x
    let v (x : ℝ) := ∫ r in Ioc (s : ℝ) (t : ℝ), u r.toNNReal x
    ContDiffOn ℝ 2 v I ∧ EqOn (scalarDiffusionGenerator a b v) (fun x => u t x-u s x) I := by
  apply contDiffOn_of_weak_scalarGenerator R hc hk
  · exact F.continuousOn_timeAverage_realTimeKernel R hNull g hg C hC hG hs
  · exact (F.continuousOn_integral_realTimeKernel_bounded R hNull (hs.trans_le hst) g hg C hG).sub
      (F.continuousOn_integral_realTimeKernel_bounded R hNull hs g hg C hG)
  · intro f hf hK hKI
    have h := F.weak_generator_timeAverage R (fun N _ hN => hNull N hN) hc hk f hf hK hKI g hg C hC hG hst
    simpa only [mul_comm] using h

/-- The same classical interior Poisson identity for the exact killed lower
CDF at any real threshold. -/
theorem timeAverage_cumulative_kernel_poisson
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (z : ℝ)
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) :
    let u (r : ℝ≥0) (x : ℝ) := (F.realTimeKernel R r x).real (Iic z)
    let v (x : ℝ) := ∫ r in Ioc (s : ℝ) (t : ℝ), u r.toNNReal x
    ContDiffOn ℝ 2 v I ∧ EqOn (scalarDiffusionGenerator a b v) (fun x => u t x-u s x) I := by
  let g := (Iic z).indicator (fun _ => (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator measurableSet_Iic
  have hG (x : ℝ) : ‖g x‖ ≤ 1 := by
    by_cases hx : x ∈ Iic z <;> simp [g,hx]
  have he (r : ℝ≥0) (x : ℝ) : (∫ y, g y ∂F.realTimeKernel R r x) =
      (F.realTimeKernel R r x).real (Iic z) := by
    rw [show g = (Iic z).indicator (fun _ => (1 : ℝ)) by rfl,
      integral_indicator measurableSet_Iic, integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul, mul_one]
  have h := F.timeAverage_realTimeKernel_poisson R hNull hc hk g hg 1 zero_le_one hG hs hst
  simpa only [he] using h

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
