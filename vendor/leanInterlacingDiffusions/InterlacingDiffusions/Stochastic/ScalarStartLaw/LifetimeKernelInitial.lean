module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeDynkin
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ReversibleKernelTests
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Joint initial concentration for the actual interior killed kernel. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- A compactly supported interior test has a bounded error at the initial
time, uniformly over all interior starts. -/
theorem norm_integral_kernel_sub_initial_le
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I) :
    ∃ C : ℝ≥0, ∀ (x : I) (t : ℝ≥0),
      ‖(∫ y, f y ∂F.kernel R (x,t)) - f x.val‖ ≤ (C : ℝ)*(t : ℝ) := by
  obtain ⟨hG,hGK,_⟩ := scalarGenerator_continuous_compactSupport R hf hK hKI
  obtain ⟨C,hC⟩ := exists_nnreal_bound_of_compactSupport hG hGK
  refine ⟨C,fun x t => ?_⟩
  rw [F.integral_kernel_dynkin R x f hf hK hKI t]
  let μ : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
  have hS (r : ℝ) : ‖∫ z, scalarDiffusionGenerator a b f z ∂F.kernel R (x,r.toNNReal)‖ ≤ (C : ℝ) := by
    let κ := F.kernel R (x,r.toNNReal)
    let : IsFiniteMeasure κ := ⟨(F.kernel_mass_le_one R _).trans_lt ENNReal.one_lt_top⟩
    exact norm_integral_subprobability_le κ (F.kernel_mass_le_one R _) C.coe_nonneg hC
  have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hS)
  simpa [μ, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal] using h

/-- At time zero the actual scalar laws concentrate in every open
neighbourhood, jointly in the starting point and the observation time. -/
theorem eventually_one_sub_lt_kernel_real_of_open
    (x : I) {U : Set ℝ} (hU : IsOpen U) (hxU : x.val ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : I × ℝ≥0 in 𝓝 (x,0), 1-ε < (F.kernel R q).real U := by
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp ((R.isOpen.inter hU).mem_nhds ⟨x.property,hxU⟩)
  let g : ContDiffBump x.val := ⟨r/4,r/2,by positivity,by linarith⟩
  have hG : tsupport (g : ℝ → ℝ) ⊆ I ∩ U := by
    rw [g.tsupport_eq]
    apply subset_trans _ hB
    intro z hz
    exact (Metric.mem_closedBall.mp hz).trans_lt (by dsimp [g]; linarith)
  have hi : tsupport (g : ℝ → ℝ) ⊆ I := hG.trans inter_subset_left
  obtain ⟨C,hC⟩ := F.norm_integral_kernel_sub_initial_le R g g.contDiff g.hasCompactSupport hi
  have hStart : ∀ᶠ q : I × ℝ≥0 in 𝓝 (x,0), g q.1.val = 1 := by
    have hm : ContinuousAt (fun q : I × ℝ≥0 => q.1.val) (x,0) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    filter_upwards [hm (Metric.ball_mem_nhds x.val g.rIn_pos)] with q hq
    exact g.one_of_mem_closedBall (Metric.mem_ball.mp hq).le
  have hTime : ∀ᶠ q : I × ℝ≥0 in 𝓝 (x,0), (C : ℝ)*(q.2 : ℝ) < ε := by
    have h : ContinuousAt (fun q : I × ℝ≥0 => (C : ℝ)*(q.2 : ℝ)) (x,0) :=
      (continuous_const.mul (NNReal.continuous_coe.comp continuous_snd)).continuousAt
    apply h.eventually_lt continuousAt_const
    simpa using hε
  filter_upwards [hStart,hTime] with q hq hqt
  have hL := (hC q.1 q.2).trans_lt hqt
  rw [hq,Real.norm_eq_abs,abs_lt] at hL
  let μ := F.kernel R q
  let : IsFiniteMeasure μ := ⟨(F.kernel_mass_le_one R _).trans_lt ENNReal.one_lt_top⟩
  have hm : (∫ z, g z ∂μ) ≤ μ.real U := by
    let j : ℝ → ℝ := U.indicator (fun _ => 1)
    have hj : (∫ z, j z ∂μ) = μ.real U := by
      rw [show j = U.indicator (fun _ => (1 : ℝ)) by rfl, integral_indicator hU.measurableSet,
        integral_const,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ]
      rfl
    rw [← hj]
    have hiG : Integrable (g : ℝ → ℝ) μ :=
      (integrable_const (1 : ℝ)).mono' g.continuous.aestronglyMeasurable
        (ae_of_all _ (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg g.nonneg]; exact g.le_one))
    apply integral_mono hiG ((integrable_const _).indicator hU.measurableSet)
    intro z
    by_cases hz : z ∈ U
    · simpa [j,hz] using g.le_one (x := z)
    · have hz' : z ∉ tsupport (g : ℝ → ℝ) := fun h => hz (hG h).2
      simp [hz,image_eq_zero_of_notMem_tsupport hz']
  change 1-ε < μ.real U
  exact (by linarith only [hL.1] : 1-ε < (∫ z, g z ∂μ)).trans_le hm

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
