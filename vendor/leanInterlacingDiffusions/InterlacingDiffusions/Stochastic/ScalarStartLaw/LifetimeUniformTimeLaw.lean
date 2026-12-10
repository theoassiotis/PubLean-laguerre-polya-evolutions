module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReversibleKernelContinuity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedReferenceApproximation
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeSemigroup

/-! Positive-time continuity of actual scalar killed rows, uniformly
over bounded measurable terminal tests. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

private theorem uniform_time_of_shift_comparison {E : Type*}
    (V : ℝ≥0 → E → ℝ) (Test : E → Prop) {s t : ℝ≥0} (hst : s < t) (ε : ℝ)
    (hShort : ∀ᶠ h in 𝓝 (0 : ℝ≥0), ∀ g, Test g → ‖V (s+h) g - V s g‖ < ε)
    (hCompare : ∀ d v : ℝ≥0, (∀ g, Test g → ‖V (s+d) g - V s g‖ < ε) →
      ∀ g, Test g → ‖V ((s+d)+v) g - V (s+v) g‖ < ε) :
    ∀ᶠ u in 𝓝 t, ∀ g, Test g → ‖V u g - V t g‖ < ε := by
  have hAbove : Tendsto (fun u : ℝ≥0 => u-t) (𝓝 t) (𝓝 0) := by
    have hC : Continuous (fun u : ℝ≥0 => u-t) := continuous_id.sub continuous_const
    have hh : Tendsto (fun u : ℝ≥0 => u-t) (𝓝 t) (𝓝 (t-t)) := hC.continuousAt.tendsto
    rwa [tsub_self] at hh
  have hBelow : Tendsto (fun u : ℝ≥0 => t-u) (𝓝 t) (𝓝 0) := by
    have hC : Continuous (fun u : ℝ≥0 => t-u) := continuous_const.sub continuous_id
    have hh : Tendsto (fun u : ℝ≥0 => t-u) (𝓝 t) (𝓝 (t-t)) := hC.continuousAt.tendsto
    rwa [tsub_self] at hh
  filter_upwards [hAbove hShort,hBelow hShort,Ioi_mem_nhds hst] with u hU hL hsu
  intro g hg
  rcases le_total t u with hlu | hul
  · have hh := hCompare (u-t) (t-s) hU g hg
    rw [show (s+(u-t))+(t-s) = u by
      rw [add_right_comm, add_tsub_cancel_of_le hst.le, add_tsub_cancel_of_le hlu],
      add_tsub_cancel_of_le hst.le] at hh
    exact hh
  · have hh := hCompare (t-u) (u-s) hL g hg
    have hs' : s ≤ u := hsu.le
    rw [show (s+(t-u))+(u-s) = t by
      rw [add_right_comm, add_tsub_cancel_of_le hs', add_tsub_cancel_of_le hul],
      add_tsub_cancel_of_le hs', norm_sub_rev] at hh
    exact hh

namespace LifetimeScalarKernelFamily

variable (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- Actual stochastic continuity at zero only needs continuity of the
test at the chosen interior starting point. -/
theorem realTimeKernel_integral_tendsto_at_zero
    (x : I) (g : ℝ → ℝ) (hg : Measurable g) (hgc : ContinuousAt g x.val)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ z, ‖g z‖ ≤ C) :
    Tendsto (fun t => ∫ y, g y ∂F.realTimeKernel R t x.val) (𝓝 0) (𝓝 (g x.val)) := by
  let X := F.interior x
  let A (t : ℝ≥0) := {ω | (t : WithTop ℝ≥0) < X.lifetime ω}
  let Z (t : ℝ≥0) := (A t).indicator (fun ω => g (X.path t ω))
  have hA (t : ℝ≥0) : MeasurableSet (A t) := ℱ.le t _ (X.survival_measurableSet t)
  have hXm (t : ℝ≥0) : Measurable (X.path t) := ((X.path_adapted t).mono (ℱ.le t)).measurable
  have hZ (t : ℝ≥0) : (∫ y, g y ∂F.realTimeKernel R t x.val) = ∫ ω, Z t ω ∂P := by
    change (∫ y, g y ∂F.realStartKernel R (x.val,t)) = _
    rw [F.realStartKernel_apply_of_mem R (x.val,t) x.property, ScalarInteriorFamily.killedLaw]
    change (∫ y, g y ∂Measure.map (X.path t) (P.restrict (A t))) = _
    rw [integral_map (hXm t).aemeasurable hg.aestronglyMeasurable, ← integral_indicator (hA t)]
  simp_rw [hZ]
  have h : (∫ _ : Ω, g x.val ∂P) = g x.val := by simp
  rw [← h]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall (fun t => ((hg.comp (hXm t)).indicator (hA t)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun t => ae_of_all _ (fun ω => by
      by_cases hw : ω ∈ A t
      · simpa only [Z, indicator_of_mem hw] using hB (X.path t ω)
      · simpa only [Z, indicator_of_notMem hw, norm_zero] using hC))
  · exact integrable_const _
  · filter_upwards [X.path_continuousAt_before_lifetime] with ω hω
    have ht := X.lifetime_pos ω
    have hnear : {t : ℝ≥0 | (t : WithTop ℝ≥0) < X.lifetime ω} ∈ 𝓝 (0 : ℝ≥0) :=
      (isOpen_lt WithTop.continuous_coe continuous_const).mem_nhds
        (show ((0 : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω from ht)
    have hg' : ContinuousAt g (X.path 0 ω) := (X.path_initial ω).symm ▸ hgc
    have hX0 : Tendsto (fun s : ℝ≥0 => X.path s ω) (𝓝 0) (𝓝 (X.path 0 ω)) :=
      (hω 0 ht).tendsto
    have hcv := hg'.tendsto.comp hX0
    change Tendsto (fun s : ℝ≥0 => g (X.path s ω)) (𝓝 0) (𝓝 (g (X.path 0 ω))) at hcv
    rw [X.path_initial ω] at hcv
    apply hcv.congr'
    filter_upwards [hnear] with t ht
    exact (indicator_of_mem (show ω ∈ A t from ht) (fun w => g (X.path t w))).symm

/-- At positive time, an actual killed row is absolutely continuous with
respect to its supported speed reference measure. -/
theorem kernel_absolutelyContinuous_speedMeasure (hc : c ∈ I) {k : ℝ} (hk : 0 < k)
    (x : I) {t : ℝ≥0} (ht : 0 < t) : F.kernel R (x,t) ≪ scalarSpeedMeasure a b I c k := by
  let μ := F.kernel R (x,t)
  have hμ : μ ≪ volume := DriftTilt.lifetimeKilledLaw_absolutelyContinuous_of_regular (F.interior x) R ht
  have hs : μ Iᶜ = 0 := by
    have h := F.realTimeKernel_compl_eq_zero R t x.val
    change F.realStartKernel R (x.val,t) Iᶜ = 0 at h
    rwa [F.realStartKernel_apply_of_mem R (x.val,t) x.property] at h
  have hμ' : μ ≪ volume.restrict I := by
    have hEq := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)
    rw [← hEq]
    exact hμ.restrict I
  exact hμ'.trans (volume_restrict_absolutelyContinuous_scalarSpeedMeasure R hc hk)

/-- The law of an actual positive-time killed observation changes
continuously under a short further evolution, uniformly over all bounded
measurable tests. -/
theorem kernel_uniform_test_increment
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (x : I) {s : ℝ≥0} (hs : 0 < s)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : ℝ≥0), ∀ g : ℝ → ℝ, Measurable g → (∀ y, ‖g y‖ ≤ 1) →
      ‖(∫ y, g y ∂F.kernel R (x,s+h)) - ∫ y, g y ∂F.kernel R (x,s)‖ < ε := by
  let ν := scalarSpeedMeasure a b I c k
  let μ := F.kernel R (x,s)
  let : IsFiniteMeasure μ := ⟨(F.kernel_mass_le_one R (x,s)).trans_lt ENNReal.one_lt_top⟩
  have hμ := F.kernel_absolutelyContinuous_speedMeasure R hc hk x hs
  let f (y : ℝ) := (μ.rnDeriv ν y).toReal
  have hf : Measurable f := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hf0 (y : ℝ) : 0 ≤ f y := ENNReal.toReal_nonneg
  have hfi : Integrable f ν := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (Measure.integrableOn_toReal_rnDeriv (μ:=μ) (ν:=ν) (measure_ne_top _ univ))
  let κ := F.realTimeKernel R
  let (h : ℝ≥0) : IsFiniteKernel (κ h) := F.realTimeKernel_finite R h
  have hκ (h : ℝ≥0) (y : ℝ) : κ h y univ ≤ 1 := F.realStartKernel_mass_le_one R (y,h)
  have hRev (h : ℝ≥0) : Measure.map Prod.swap (ν ⊗ₘ κ h) = ν ⊗ₘ κ h :=
    F.speedPairMeasure_swap R hnull hc hk h
  have hApprox : ∀ δ > (0 : ℝ), ∃ g : ℝ → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g ν ∧
      (∫ y, ‖f y-g y‖ ∂ν) ≤ δ ∧
      ∀ᵐ y ∂ν, Tendsto (fun h => ∫ z, g z ∂κ h y) (𝓝 0) (𝓝 (g y)) := by
    intro δ hδ
    obtain ⟨g,hg,hg0,hgc,⟨C,hC,hB⟩,hgi,he⟩ :=
      exists_speed_nonnegative_approximation R hc hk f hf hf0 hfi hδ
    refine ⟨g,hg,hg0,hgi,he,?_⟩
    filter_upwards [ae_iff.mpr (scalarSpeedMeasure_compl_eq_zero R : ν Iᶜ = 0)] with y hy
    exact F.realTimeKernel_integral_tendsto_at_zero R ⟨y,hy⟩ g hg (hgc y hy) C hC hB
  filter_upwards [reversibleKernel_uniform_tests_at_zero ν κ hκ hRev f hf hfi hApprox ε hε] with h hδ
  intro g hg hB
  rw [F.chapman_kolmogorov R hnull]
  change ‖(∫ y, g y ∂μ.bind (κ h)) - ∫ y, g y ∂μ‖ < ε
  rw [integral_bind_finiteKernel_bounded μ (κ h) g hg 1 hB,
    ← integral_toReal_rnDeriv_mul hμ, ← integral_toReal_rnDeriv_mul hμ]
  exact hδ g hg hB

/-- A bounded measurable test of the actual killed law at two successive
times is the iterated action of the actual kernels. -/
theorem integral_kernel_add
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (x : I) (s t : ℝ≥0) (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, ‖g y‖ ≤ C) :
    (∫ y, g y ∂F.kernel R (x,s+t)) =
      ∫ y, (∫ z, g z ∂F.realTimeKernel R t y) ∂F.kernel R (x,s) := by
  let μ := F.kernel R (x,s)
  let : IsFiniteMeasure μ := ⟨(F.kernel_mass_le_one R (x,s)).trans_lt ENNReal.one_lt_top⟩
  rw [F.chapman_kolmogorov R hnull]
  change (∫ y, g y ∂μ.bind (F.realTimeKernel R t)) = _
  exact integral_bind_finiteKernel_bounded μ _ g hg C hC

/-- The actual positive-time killed marginal is continuous in time,
uniformly over all bounded measurable terminal tests. -/
theorem kernel_uniform_test_continuity_in_time
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) (x : I) {t : ℝ≥0} (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 t, ∀ g : ℝ → ℝ, Measurable g → (∀ y, ‖g y‖ ≤ 1) →
      ‖(∫ y, g y ∂F.kernel R (x,u)) - ∫ y, g y ∂F.kernel R (x,t)‖ < ε := by
  let s := t/2
  have hs : 0 < s := div_pos ht (by norm_num)
  have hst : s < t := div_lt_self ht (by norm_num)
  let V (u : ℝ≥0) (g : ℝ → ℝ) := ∫ y, g y ∂F.kernel R (x,u)
  let Test (g : ℝ → ℝ) := Measurable g ∧ ∀ y, ‖g y‖ ≤ 1
  have hShort : ∀ᶠ h in 𝓝 (0 : ℝ≥0), ∀ g, Test g → ‖V (s+h) g - V s g‖ < ε := by
    filter_upwards [F.kernel_uniform_test_increment R hnull hc (k:=1) (by norm_num) x hs ε hε] with h hh
    exact fun g hg => hh g hg.1 hg.2
  have hCompare (d v : ℝ≥0) (hd : ∀ g, Test g → ‖V (s+d) g - V s g‖ < ε) :
      ∀ g, Test g → ‖V ((s+d)+v) g - V (s+v) g‖ < ε := by
    intro g hg
    let G (y : ℝ) := ∫ z, g z ∂F.realTimeKernel R v y
    have he (u : ℝ≥0) : V (u+v) g = V u G := F.integral_kernel_add R hnull x u v g hg.1 1 hg.2
    rw [he (s+d),he s]
    exact hd G ⟨hg.1.stronglyMeasurable.integral_kernel.measurable,fun y =>
      norm_integral_subprobability_le (F.realTimeKernel R v y)
        (F.realStartKernel_mass_le_one R (y,v)) zero_le_one hg.2⟩
  filter_upwards [uniform_time_of_shift_comparison V Test hst ε hShort hCompare] with u hu
  exact fun g hg hgB => hu g ⟨hg,hgB⟩

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
