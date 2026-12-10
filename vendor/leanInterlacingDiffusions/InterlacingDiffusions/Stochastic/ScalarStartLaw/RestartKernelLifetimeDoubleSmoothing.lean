module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeSmoothedJets
public import InterlacingDiffusions.Analysis.ScalarScaleDerivativePDE

/-! Time smoothing twice supplies the extra joint spatial derivative of the
time jet used by the source dual C entry. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions.Analysis
open scoped NNReal ENNReal Topology ProbabilityTheory Interval

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- The literal initial time occupation of a bounded Borel terminal test is
again a bounded Borel test, by the actual measurable kernel. -/
theorem measurable_initialTimeAverage (g : ℝ → ℝ) (hg : Measurable g)
    (δ : ℝ≥0) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C) :
    let V (x : ℝ) := ∫ r in Ioc (0 : ℝ) (δ : ℝ), ∫ y, g y ∂F.realTimeKernel R r.toNNReal x
    Measurable V ∧ ∀ x, ‖V x‖ ≤ (δ : ℝ)*C := by
  let H (p : ℝ × ℝ) := ∫ y, g y ∂F.realTimeKernel R p.2.toNNReal p.1
  have hH : Measurable H := ((hg.stronglyMeasurable.integral_kernel (κ := F.realStartKernel R)).measurable).comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
  refine ⟨hH.stronglyMeasurable.integral_prod_right'.measurable,fun x => ?_⟩
  change ‖∫ r in Ioc (0 : ℝ) (δ : ℝ), H (x,r)‖ ≤ (δ : ℝ)*C
  rw [← intervalIntegral.integral_of_le δ.coe_nonneg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (δ : ℝ))
    (C := C) (f := fun r => H (x,r)) (fun r _ => by
      let μ := F.realTimeKernel R r.toNNReal x
      have hμ : μ univ ≤ 1 := F.realStartKernel_mass_le_one R (x,r.toNNReal)
      let : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
      exact norm_integral_subprobability_le μ hμ hC hG)
  simpa only [H,sub_zero,abs_of_nonneg δ.coe_nonneg,mul_comm] using h

/-- Chapman–Kolmogorov turns every actual time average into a single actual
row tested against the bounded initial occupation function. -/
theorem integral_initialTimeAverage_eq
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C)
    (s δ : ℝ≥0) (x : ℝ) :
    (∫ y, (∫ r in Ioc (0 : ℝ) (δ : ℝ), ∫ z, g z ∂F.realTimeKernel R r.toNNReal y)
      ∂F.realTimeKernel R s x) =
      ∫ r in Ioc (s : ℝ) ((s : ℝ)+(δ : ℝ)), ∫ z, g z ∂F.realTimeKernel R r.toNNReal x := by
  let μ := F.realTimeKernel R s x
  have hμ : μ univ ≤ 1 := F.realStartKernel_mass_le_one R (x,s)
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  let ν := volume.restrict (Ioc (0 : ℝ) (δ : ℝ))
  let : IsFiniteMeasure ν := ⟨by dsimp only [ν]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let H (r y : ℝ) := ∫ z, g z ∂F.realTimeKernel R r.toNNReal y
  have hH : Measurable (Function.uncurry H) :=
    ((hg.stronglyMeasurable.integral_kernel (κ := F.realStartKernel R)).measurable).comp
    (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))
  have hHi : Integrable (Function.uncurry H) (ν.prod μ) :=
    Integrable.of_bound hH.aestronglyMeasurable C (ae_of_all _ fun p => by
      let η := F.realTimeKernel R p.1.toNNReal p.2
      have hη : η univ ≤ 1 := F.realStartKernel_mass_le_one R (p.2,p.1.toNNReal)
      let : IsFiniteMeasure η := ⟨hη.trans_lt ENNReal.one_lt_top⟩
      exact norm_integral_subprobability_le η hη hC hG)
  have hMarkov (r : ℝ≥0) : (∫ y, ∫ z, g z ∂F.realTimeKernel R r y ∂μ) =
      ∫ z, g z ∂F.realTimeKernel R (s+r) x := by
    by_cases hx : x ∈ I
    · have he (u : ℝ≥0) : F.realTimeKernel R u x = F.kernel R (⟨x,hx⟩,u) :=
        F.realStartKernel_apply_of_mem R (x,u) hx
      dsimp only [μ]
      rw [he s,he (s+r)]
      exact (F.integral_kernel_add R hnull ⟨x,hx⟩ s r g hg C hG).symm
    · have he (u : ℝ≥0) : F.realTimeKernel R u x = 0 := F.realStartKernel_apply_of_notMem R (x,u) hx
      simp only [μ,he,integral_zero_measure]
  change (∫ y, (∫ r in Ioc (0 : ℝ) (δ : ℝ), H r y) ∂μ) = _
  calc
    _ = ∫ r in Ioc (0 : ℝ) (δ : ℝ), ∫ y, H r y ∂μ := (integral_integral_swap hHi).symm
    _ = ∫ r in Ioc (0 : ℝ) (δ : ℝ), H ((s : ℝ)+r) x := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      change (∫ y, H r y ∂μ) = ∫ z, g z ∂F.realTimeKernel R ((s : ℝ)+r).toNNReal x
      rw [Real.toNNReal_add s.coe_nonneg hr.1.le, Real.toNNReal_coe]
      exact hMarkov r.toNNReal
    _ = _ := by
      rw [← intervalIntegral.integral_of_le δ.coe_nonneg,
        ← intervalIntegral.integral_of_le (le_add_of_nonneg_right δ.coe_nonneg)]
      simpa only [add_zero,H] using (intervalIntegral.integral_comp_add_left
        (a := 0) (b := (δ : ℝ)) (fun r => H r x) (s : ℝ))

set_option maxHeartbeats 750000 in
/-- The true doubly smoothed row has a jointly continuous spatial derivative
of its time jet, in addition to the ordinary backward C¹,² jets. -/
theorem exists_doublySmoothed_realTimeKernel_backward_jets
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (g : ℝ → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C) (ε δ : ℝ≥0) :
    let U (t x : ℝ) := ∫ r in Ioc t (t+(ε : ℝ)), ∫ s in Ioc r (r+(δ : ℝ)),
      ∫ y, g y ∂F.realTimeKernel R s.toNNReal x
    ∃ J : C12JetsOn (Ioi 0 ×ˢ I) U, ∃ ptx : ℝ → ℝ → ℝ,
      (∀ t > 0, ∀ x ∈ I, J.time t x = a x * J.hessian t x 1 1 + b x * J.space t x 1) ∧
      (∀ t > 0, ∀ x ∈ I, HasDerivAt (J.time t) (ptx t x) x) ∧
      ContinuousOn (Function.uncurry ptx) (Ioi 0 ×ˢ I) := by
  let K (s x : ℝ) := ∫ y, g y ∂F.realTimeKernel R s.toNNReal x
  let V (r x : ℝ) := ∫ s in Ioc r (r+(δ : ℝ)), K s x
  let q (x : ℝ) := ∫ s in Ioc (0 : ℝ) (δ : ℝ), K s x
  let L (r x : ℝ) := ∫ y, q y ∂F.realTimeKernel R r.toNNReal x
  let U (t x : ℝ) := ∫ r in Ioc t (t+(ε : ℝ)), V r x
  let A (t x : ℝ) := ∫ r in Ioc t (t+(ε : ℝ)), L r x
  let D : Set (ℝ × ℝ) := Ioi 0 ×ˢ I
  have hD : IsOpen D := isOpen_Ioi.prod R.isOpen
  have hnull := fun N (_ : MeasurableSet N) hN => hNull N hN
  obtain ⟨hq,hqB⟩ := F.measurable_initialTimeAverage R g hg δ C hC hG
  have hCδ : 0 ≤ (δ : ℝ)*C := mul_nonneg δ.coe_nonneg hC
  have hLV (r : ℝ) (hr : 0 ≤ r) (x : ℝ) : L r x = V r x := by
    have he := F.integral_initialTimeAverage_eq R hnull g hg C hC hG r.toNNReal δ x
    simpa only [Real.coe_toNNReal _ hr] using he
  have hAU : EqOn (Function.uncurry A) (Function.uncurry U) D := by
    intro p hp
    change (∫ r in Ioc p.1 (p.1+(ε : ℝ)), L r p.2) = ∫ r in Ioc p.1 (p.1+(ε : ℝ)), V r p.2
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact hLV r (hp.1.le.trans hr.1.le) p.2
  obtain ⟨J₀,hBack⟩ := F.exists_smoothed_realTimeKernel_backward_jets R hNull hc hk q hq ((δ : ℝ)*C) hCδ hqB ε.coe_nonneg
  obtain ⟨J₁,_⟩ := F.exists_smoothed_realTimeKernel_backward_jets R hNull hc hk g hg C hC hG δ.coe_nonneg
  let J := J₀.congr hD hAU
  let ptx (r x : ℝ) := J₁.space (r+(ε : ℝ)) x 1-J₁.space r x 1
  refine ⟨J,ptx,hBack,?_,?_⟩
  · intro t ht x hx
    have hT : 0 < t+(ε : ℝ) := add_pos_of_pos_of_nonneg ht ε.coe_nonneg
    have hd₁ := (J₁.scalar_hasDerivAt_space (show (t+(ε : ℝ),x) ∈ D from ⟨hT,hx⟩))
    have hd₂ := (J₁.scalar_hasDerivAt_space (show (t,x) ∈ D from ⟨ht,hx⟩))
    apply (hd₁.sub hd₂).congr_of_eventuallyEq
    filter_upwards [R.isOpen.mem_nhds hx] with y hy
    have hd := F.hasDerivAt_timeAverage R hnull hc y q hq ((δ : ℝ)*C) hCδ hqB ht ε.coe_nonneg
    have hEq := (J₀.hasDerivAt_time t y ⟨ht,hy⟩).unique hd
    change J.time t y = V (t+(ε : ℝ)) y - V t y
    change J₀.time t y = L (t+(ε : ℝ)) y-L t y at hEq
    rwa [hLV _ hT.le,hLV _ ht.le] at hEq
  · have hJ : ContinuousOn (fun p : ℝ × ℝ => J₁.space p.1 p.2 1) D :=
      J₁.continuous_space.clm_apply continuousOn_const
    have hm : Continuous (fun p : ℝ × ℝ => (p.1+(ε : ℝ),p.2)) := (continuous_fst.add continuous_const).prodMk continuous_snd
    have hMaps : MapsTo (fun p : ℝ × ℝ => (p.1+(ε : ℝ),p.2)) D D :=
      fun _ h => ⟨add_pos_of_pos_of_nonneg h.1 ε.coe_nonneg,h.2⟩
    exact (hJ.comp hm.continuousOn hMaps).sub hJ

/-- Applying the source C-entry derivative to a genuine doubly smoothed row
produces the dual backward jets, with source speed normalization. -/
theorem exists_doublySmoothed_realTimeKernel_dualC_jets
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (g : ℝ → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, ‖g y‖ ≤ C) (ε δ : ℝ≥0) :
    let U (t x : ℝ) := ∫ r in Ioc t (t+(ε : ℝ)), ∫ s in Ioc r (r+(δ : ℝ)),
      ∫ y, g y ∂F.realTimeKernel R s.toNNReal x
    ∃ Q : C12JetsOn (Ioi 0 ×ˢ I) (scalarBlockCEntry a b c k U),
      ∀ t > 0, ∀ x ∈ I,
        Q.time t x = a x * Q.hessian t x 1 1 + (deriv a x-b x) * Q.space t x 1 := by
  obtain ⟨J,ptx,hPDE,hptx,hCont⟩ := F.exists_doublySmoothed_realTimeKernel_backward_jets R hNull hc hk g hg C hC hG ε δ
  exact R.exists_scalarBlockCEntry_jets isOpen_Ioi (ordConnected_Ioi (a := (0 : ℝ)))
    hc hk J hPDE hptx hCont

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
