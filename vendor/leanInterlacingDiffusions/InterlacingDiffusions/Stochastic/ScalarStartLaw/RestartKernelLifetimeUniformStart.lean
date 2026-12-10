module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeHitTest

/-! Uniform bounded-measurable test continuity in interior start and positive
time follows from uniform time continuity at the comparison start. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- Uniform time continuity at a fixed positive time and interior start gives
joint uniform continuity over the entire class of bounded measurable tests.
The neighborhood of starts is determined by an actual stopped wall hit. -/
theorem kernel_uniform_test_continuity_startTime_of_time
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) {t : ℝ≥0} (ht : 0 < t)
    (hTime : ∀ ε > (0 : ℝ), ∀ᶠ u in 𝓝 t, ∀ g : ℝ → ℝ, Measurable g →
      (∀ y, ‖g y‖ ≤ 1) → ‖(∫ y, g y ∂F.kernel R (x,u)) - ∫ y, g y ∂F.kernel R (x,t)‖ < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : I × ℝ≥0 in 𝓝 (x,t), ∀ g : ℝ → ℝ, Measurable g → (∀ y, ‖g y‖ ≤ 1) →
      ‖(∫ y, g y ∂F.kernel R p) - ∫ y, g y ∂F.kernel R (x,t)‖ < ε := by
  obtain ⟨η,hη,hBall⟩ := Metric.mem_nhds_iff.mp (hTime (ε/8) (by positivity))
  let δ := min (t/4) (η.toNNReal/4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδt : (δ : ℝ) ≤ (t : ℝ)/4 := by
    exact_mod_cast (min_le_left (t/4) (η.toNNReal/4))
  have hδη : (δ : ℝ) ≤ η/4 := by
    have h := NNReal.coe_le_coe.mpr (min_le_right (t/4) (η.toNNReal/4))
    simpa only [NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal η hη.le] using h
  have hNear (v : ℝ≥0) (hv : dist v t < (δ : ℝ)) :
      δ ≤ v ∧ v ∈ Metric.ball t η ∧ ∀ r ≤ δ, v-r ∈ Metric.ball t η := by
    have hvm := abs_lt.mp (by simpa only [NNReal.dist_eq] using hv : |(v:ℝ)-(t:ℝ)| < δ)
    have hδv : δ ≤ v := NNReal.coe_le_coe.mp (by linarith only [hvm.1,hδt,δ.coe_nonneg])
    refine ⟨hδv,hv.trans_le (by linarith only [hδη,hη]),?_⟩
    intro r hr
    have hr' : (r : ℝ) ≤ (δ : ℝ) := NNReal.coe_le_coe.mpr hr
    change dist (v-r) t < η
    rw [NNReal.dist_eq, NNReal.coe_sub (hr.trans hδv), abs_lt]
    constructor
    · linarith only [hvm.1,hr',hδη,hη]
    · linarith only [hvm.2,r.coe_nonneg,hδη,hη]
  have hFirst : Tendsto (Prod.fst : I × ℝ≥0 → I) (𝓝 (x,t)) (𝓝 x) := continuous_fst.continuousAt
  have hSecond : Tendsto (Prod.snd : I × ℝ≥0 → ℝ≥0) (𝓝 (x,t)) (𝓝 t) := continuous_snd.continuousAt
  filter_upwards [hFirst.eventually (F.eventually_nhds_capped_interior_hit R x hδ (show 0 < ε/8 by positivity)),
    hSecond.eventually (Metric.ball_mem_nhds t (NNReal.coe_pos.mpr hδ))] with p hHit hpt
  obtain ⟨r,hr,D,hD,hCap,hLive,hBad⟩ := hHit
  obtain ⟨hδp,hpη,hShiftη⟩ := hNear p.2 hpt
  intro g hg hG
  let H (y : I) (v : ℝ≥0) := ∫ z, g z ∂F.kernel R (y,v)
  have hxv : ‖H x p.2 - H x t‖ < ε/8 := hBall hpη g hg hG
  have he (y : I) (v : ℝ≥0) : F.realStartKernel R (y.val,v) = F.kernel R (y,v) :=
    F.realStartKernel_apply_of_mem R (y.val,v) y.property
  have hClose (s : ℝ≥0) (hs : s ≤ δ) :
      ‖(∫ y, g y ∂F.realStartKernel R (x.val,p.2-s)) - ∫ y, g y ∂F.realStartKernel R (x.val,p.2)‖ ≤ ε/4 := by
    rw [he,he]
    change ‖H x (p.2-s) - H x p.2‖ ≤ ε/4
    have hxs : ‖H x (p.2-s) - H x t‖ < ε/8 := hBall (hShiftη s hs) g hg hG
    calc
      _ = ‖(H x (p.2-s)-H x t) - (H x p.2-H x t)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖H x (p.2-s)-H x t‖ + ‖H x p.2-H x t‖ := norm_sub_le _ _
      _ ≤ ε/4 := by linarith only [hxs,hxv]
  have hBound := F.norm_boundedTest_sub_le_of_hit R hNull x p.1 hδp g hg
    zero_le_one hG (show 0 ≤ ε/4 by positivity) hClose hr hD hCap hLive
  rw [he,he] at hBound
  change ‖H p.1 p.2 - H x t‖ < ε
  calc
    _ = ‖(H p.1 p.2-H x p.2) + (H x p.2-H x t)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖H p.1 p.2-H x p.2‖ + ‖H x p.2-H x t‖ := norm_add_le _ _
    _ < ε := by linarith only [hBound,hBad,hxv,hε]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
