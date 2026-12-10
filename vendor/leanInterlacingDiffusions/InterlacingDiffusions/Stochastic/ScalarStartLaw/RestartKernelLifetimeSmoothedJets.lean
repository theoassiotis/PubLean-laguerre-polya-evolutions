module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeSmoothedHeat
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelJointElliptic
public import InterlacingDiffusions.Analysis.C12LocalJets

/-! Genuine joint C¹,² jets of the time-smoothed actual killed rows. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal Topology ProbabilityTheory Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

private theorem continuousOn_bounded_shiftedAverage {I : Set ℝ} {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Ioi 0 ×ˢ I)) {ε : ℝ} (hε : 0 ≤ ε)
    (C : ℝ) (hC : 0 ≤ C) (hB : ∀ t x, ‖K t x‖ ≤ C) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ r in Ioc p.1 (p.1+ε), K r p.2) (Ioi 0 ×ˢ I) := by
  let f (p : ℝ × ℝ) (r : ℝ) := K (p.1+r) p.2
  let N (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (z.1.1+z.2,z.1.2)
  have hComp : Continuous N :=
    (((continuous_fst.comp continuous_fst).add continuous_snd).prodMk (continuous_snd.comp continuous_fst))
  have hNC : MapsTo N ((Ioi 0 ×ˢ I) ×ˢ Icc 0 ε) (Ioi 0 ×ˢ I) := by
    intro z hz
    exact ⟨add_pos_of_pos_of_nonneg hz.1.1 hz.2.1,hz.1.2⟩
  have hf : ContinuousOn (Function.uncurry f) ((Ioi 0 ×ˢ I) ×ˢ Icc 0 ε) :=
    hK.comp hComp.continuousOn hNC
  have hA := continuousOn_intervalPrimitive_parameter (f := f) hf C hC (fun p _ r _ => hB (p.1+r) p.2)
  let atEnd (p : ℝ × ℝ) := (p,ε)
  have hMap : Continuous atEnd := continuous_id.prodMk continuous_const
  have hEnd : MapsTo atEnd (Ioi 0 ×ˢ I) ((Ioi 0 ×ˢ I) ×ˢ Icc 0 ε) := fun p hp => ⟨hp,⟨hε,le_rfl⟩⟩
  have hAε : ContinuousOn (fun p : ℝ × ℝ => ∫ r in 0..ε, f p r) (Ioi 0 ×ˢ I) :=
    hA.comp hMap.continuousOn hEnd
  apply hAε.congr
  intro p _
  change (∫ r in Ioc p.1 (p.1+ε), K r p.2) = ∫ r in 0..ε, K (p.1+r) p.2
  rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right hε)]
  have hShift : (∫ r in 0..ε, K (p.1+r) p.2) = ∫ r in p.1..p.1+ε, K r p.2 := by
    simpa only [add_zero] using (intervalIntegral.integral_comp_add_left
      (a := 0) (b := ε) (fun r => K r p.2) p.1)
  exact hShift.symm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- A positive-time actual row applied to a bounded measurable test is
jointly continuous in real time and in its interior starting coordinate. -/
theorem continuousOn_realTimeKernel_bounded_posTime
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hG : ∀ y, ‖g y‖ ≤ C) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ y, g y ∂F.realTimeKernel R p.1.toNNReal p.2) (Ioi 0 ×ˢ I) := by
  let D : Set (ℝ × ℝ) := Ioi 0 ×ˢ I
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_continuousAt.mpr
  intro p
  let Z (q : D) : I × ℝ≥0 := (⟨q.val.2,q.property.2⟩,q.val.1.toNNReal)
  have hZ : Continuous Z := by
    apply Continuous.prodMk
    · exact (continuous_snd.comp continuous_subtype_val).subtype_mk (fun q => q.property.2)
    · exact continuous_real_toNNReal.comp (continuous_fst.comp continuous_subtype_val)
  have h := F.continuousAt_integral_kernel_bounded R hNull (Z p).1
    (Real.toNNReal_pos.mpr p.property.1) g hg C hG
  have he (q : D) : F.realTimeKernel R q.val.1.toNNReal q.val.2 = F.kernel R (Z q) :=
    F.realStartKernel_apply_of_mem R (q.val.2,q.val.1.toNNReal) q.property.2
  change ContinuousAt (fun q : D => ∫ y, g y ∂F.realTimeKernel R q.val.1.toNNReal q.val.2) p
  simpa only [ContinuousAt, Function.comp_def, he] using h.tendsto.comp hZ.continuousAt.tendsto

set_option maxHeartbeats 1200000 in
/-- Positive fixed-width smoothing gives an actual C¹,² backward solution
for every bounded Borel terminal test, with joint continuity of all displayed
jets. The carrier is the open source interval and positive time. -/
theorem exists_smoothed_realTimeKernel_backward_jets
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (g : ℝ → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C) {ε : ℝ} (hε : 0 ≤ ε) :
    let U (t x : ℝ) := ∫ r in Ioc t (t+ε), ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
    ∃ J : C12JetsOn (Ioi 0 ×ˢ I) U, ∀ t > 0, ∀ x ∈ I,
      J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1 := by
  let K (t x : ℝ) := ∫ y, g y ∂F.realTimeKernel R t.toNNReal x
  let D : Set ℝ := Ioi 0
  let U (t x : ℝ) := ∫ r in Ioc t (t+ε), K r x
  let W (t x : ℝ) := K (t+ε) x-K t x
  have hK : ContinuousOn (Function.uncurry K) (D ×ˢ I) :=
    F.continuousOn_realTimeKernel_bounded_posTime R hNull g hg C hG
  have hW : ContinuousOn (Function.uncurry W) (D ×ˢ I) := by
    have hM : Continuous (fun p : ℝ × ℝ => (p.1+ε,p.2)) := (continuous_fst.add continuous_const).prodMk continuous_snd
    exact (hK.comp hM.continuousOn (fun _ hp => ⟨add_pos_of_pos_of_nonneg hp.1 hε,hp.2⟩)).sub hK
  have hKB (t x : ℝ) : ‖K t x‖ ≤ C := by
    let μ := F.realTimeKernel R t.toNNReal x
    have hm : μ univ ≤ 1 := F.realStartKernel_mass_le_one R (x,t.toNNReal)
    let : IsFiniteMeasure μ := ⟨hm.trans_lt ENNReal.one_lt_top⟩
    exact norm_integral_subprobability_le μ hm hC hG
  have hWB (t : ℝ) (_ : t ∈ D) (x : ℝ) (_ : x ∈ I) : ‖W t x‖ ≤ C+C :=
    (norm_sub_le _ _).trans (add_le_add (hKB _ _) (hKB _ _))
  have hU : ContinuousOn (Function.uncurry U) (D ×ˢ I) :=
    continuousOn_bounded_shiftedAverage hK hε C hC hKB
  have hBackward (t : ℝ) (ht : t ∈ D) :=
    F.smoothed_realTimeKernel_backward R hNull hc hk g hg C hC hG (show 0<t from ht) hε
  have hTime (t : ℝ) (ht : t ∈ D) (x : ℝ) : HasDerivAt (fun s => U s x) (W t x) t :=
    F.hasDerivAt_timeAverage R (fun N _ hN => hNull N hN) hc x g hg C hC hG (show 0<t from ht) hε
  have hC2 (t : ℝ) (ht : t ∈ D) : ContDiffOn ℝ 2 (U t) I := (hBackward t ht).1
  have hPDE (t : ℝ) (ht : t ∈ D) : EqOn (scalarDiffusionGenerator a b (U t)) (W t) I :=
    fun x hx => ((hBackward t ht).2 x hx).unique (hTime t ht x)
  obtain ⟨hSpace,hHessian⟩ := continuousOn_spatial_derivatives_of_scalarGenerator R hc hk hU hW hC2 hPDE
    (C+C) (add_nonneg hC hC) hWB
  let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
  let LL : (ℝ →L[ℝ] ℝ) ≃L[ℝ] (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) := ContinuousLinearMap.toSpanSingletonCLE
  let J : C12JetsOn (D ×ˢ I) U :=
    { time := W
      space := fun t x => L (deriv (U t) x)
      hessian := fun t x => LL (L (deriv (deriv (U t)) x))
      continuous_value := hU
      continuous_time := hW
      continuous_space := L.continuous.comp_continuousOn hSpace
      continuous_hessian := LL.continuous.comp_continuousOn (L.continuous.comp_continuousOn hHessian)
      hasDerivAt_time := fun t x hx => hTime t hx.1 x
      hasFDerivAt_space := fun t x hx =>
        (((hC2 t hx.1).contDiffAt (R.isOpen.mem_nhds hx.2)).differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt
      hasFDerivAt_hessian := fun t x hx => by
        have h : ContDiffAt ℝ 1 (deriv (U t)) x := ((hC2 t hx.1).contDiffAt
          (R.isOpen.mem_nhds hx.2)).derivWithin (by norm_num)
        have h' := (h.differentiableAt one_ne_zero).hasDerivAt
        exact ((L.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x h').hasFDerivAt }
  refine ⟨J,?_⟩
  intro t ht x hx
  change W t x = a x * (LL (L (deriv (deriv (U t)) x))) 1 1 + b x * (L (deriv (U t) x)) 1
  rw [← hPDE t ht hx]
  simp [L,LL,scalarDiffusionGenerator]

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
