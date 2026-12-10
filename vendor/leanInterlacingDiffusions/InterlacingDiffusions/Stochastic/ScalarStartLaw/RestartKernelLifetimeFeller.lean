module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeHitTest

/-! Interior-start Feller continuity of the actual lifetime-killed tests.
A nearby start reaches the comparison point quickly with high probability,
by the source scale and Green estimates on an interior compact interval. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- The actual killed transition applied to a bounded continuous test is
jointly continuous in its interior start and positive observation time. -/
theorem continuous_integral_kernel_start_posTime
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N) (g : ℝ →ᵇ ℝ) :
    Continuous (fun p : I × {t : ℝ≥0 // 0 < t} => ∫ y, g y ∂F.kernel R (p.1,p.2.val)) := by
  let H (z : I) (v : ℝ≥0) := ∫ y, g y ∂F.realStartKernel R (z.val,v)
  have he (z : I) (t : ℝ≥0) : F.kernel R (z,t) = F.realStartKernel R (z.val,t) :=
    (F.realStartKernel_apply_of_mem R (z.val,t) z.property).symm
  simp_rw [he]
  change Continuous (fun p : I × {t : ℝ≥0 // 0 < t} => H p.1 p.2.val)
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,⟨t,ht0⟩⟩
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have htime0 : ContinuousAt (H x) t :=
    (F.continuous_integral_realStartKernel R (fun N _ hN => hNull N hN) x.val g).continuousAt
  obtain ⟨ηt,hηt,hTclose⟩ := Metric.continuousAt_iff.mp htime0 (ε/8) (by positivity)
  let δ := min (t/4) (ηt.toNNReal/4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδt : (δ : ℝ) ≤ (t : ℝ)/4 := by
    exact_mod_cast (min_le_left (t/4) (ηt.toNNReal/4))
  have hδη : (δ : ℝ) ≤ ηt/4 := by
    have h := NNReal.coe_le_coe.mpr (min_le_right (t/4) (ηt.toNNReal/4))
    simpa only [NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal ηt hηt.le] using h
  have hTnear (v : ℝ≥0) (hv : dist v t < (δ : ℝ)) :
      δ ≤ v ∧ dist (H x v) (H x t) < ε/8 ∧
      ∀ r ≤ δ, ‖H x (v-r) - H x v‖ ≤ ε/4 := by
    have hvm := (abs_lt.mp (by simpa only [NNReal.dist_eq] using hv : |(v:ℝ)-(t:ℝ)| < δ))
    have hδv : δ ≤ v := NNReal.coe_le_coe.mp (by linarith only [hvm.1,hδt])
    have hxv := hTclose (hv.trans_le (by linarith only [hδη,hηt]))
    refine ⟨hδv,hxv,?_⟩
    intro r hr
    have hr' : (r : ℝ) ≤ (δ : ℝ) := NNReal.coe_le_coe.mpr hr
    have hvr : dist (v-r) t < ηt := by
      rw [NNReal.dist_eq, NNReal.coe_sub (hr.trans hδv), abs_lt]
      constructor
      · linarith only [hvm.1,hr',hδη,hηt]
      · linarith only [hvm.2,r.coe_nonneg,hδη,hηt]
    have hxr := hTclose hvr
    have htri := (dist_triangle (H x (v-r)) (H x t) (H x v)).trans_lt
      (add_lt_add hxr ((dist_comm (H x t) (H x v)).trans_lt hxv))
    rw [dist_eq_norm] at htri
    linarith only [htri]
  let η := ε/(4*(‖g‖+1))
  have hη : 0 < η := by positivity
  obtain ⟨d,hd,hStart⟩ := Metric.mem_nhds_iff.mp (F.eventually_nhds_capped_interior_hit R x hδ hη)
  refine ⟨min d (δ : ℝ), lt_min hd (NNReal.coe_pos.mpr hδ), ?_⟩
  rintro ⟨y,⟨v,_⟩⟩ hp
  change max (dist y x) (dist v t) < min d (δ : ℝ) at hp
  have hxy : y ∈ Metric.ball x d := ((max_lt_iff.mp hp).1).trans_le (min_le_left _ _)
  have htv : dist v t < (δ : ℝ) := ((max_lt_iff.mp hp).2).trans_le (min_le_right _ _)
  obtain ⟨hδv,hxv,hClose⟩ := hTnear v htv
  obtain ⟨r,hr,D,hD,hCap,hHit,hBad⟩ := hStart hxy
  have hSpatial : dist (H y v) (H x v) < 3*ε/4 := by
    have hNorm := F.norm_boundedTest_sub_le_of_hit R hNull x y hδv g g.continuous.measurable
      (norm_nonneg g) g.norm_coe_le_norm (by positivity : 0 ≤ ε/4) hClose hr hD hCap hHit
    rw [dist_eq_norm]
    apply hNorm.trans_lt
    have hp := (lt_div_iff₀ (by positivity : 0 < 4*(‖g‖+1))).mp hBad
    nlinarith only [hp, measureReal_nonneg (μ := P) (s := Dᶜ)]
  have htri := (dist_triangle (H y v) (H x v) (H x t)).trans_lt (add_lt_add hSpatial hxv)
  change dist (H y v) (H x t) < ε
  linarith only [htri,hε]

/-- For each finite time and bounded continuous test, the actual lifetime
killed transition is continuous at every interior starting point. -/
theorem continuous_integral_kernel_start
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (t : ℝ≥0) (g : ℝ →ᵇ ℝ) :
    Continuous (fun x : I => ∫ y, g y ∂F.kernel R (x,t)) := by
  by_cases ht : t = 0
  · subst t
    simp_rw [F.kernel_zero R, integral_dirac]
    exact g.continuous.comp continuous_subtype_val
  · let t₀ : {v : ℝ≥0 // 0 < v} := ⟨t,bot_lt_iff_ne_bot.mpr ht⟩
    have hC : Continuous (fun p : I × {v : ℝ≥0 // 0 < v} => ∫ y, g y ∂F.kernel R (p.1,p.2.val)) :=
      F.continuous_integral_kernel_start_posTime R hNull g
    have hm : Continuous (fun x : I => (x,t₀)) := continuous_id.prodMk continuous_const
    change Continuous ((fun p : I × {v : ℝ≥0 // 0 < v} => ∫ y, g y ∂F.kernel R (p.1,p.2.val)) ∘
      fun x : I => (x,t₀))
    exact hC.comp hm

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
