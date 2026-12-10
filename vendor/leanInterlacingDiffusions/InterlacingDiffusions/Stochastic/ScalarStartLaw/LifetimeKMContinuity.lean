module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKMChamberSemigroup
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKMAllTime
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelInitial
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeUniformContinuity

/-! Uniform positive-time continuity of the actual chamber transitions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem norm_integral_pi_sub_le {n : ℕ} (μ ν : Fin n → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hμ : ∀ i, μ i univ ≤ 1) (hν : ∀ i, ν i univ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hNear : ∀ i (g : ℝ → ℝ), Measurable g → (∀ y, ‖g y‖ ≤ 1) →
      ‖(∫ y, g y ∂μ i) - ∫ y, g y ∂ν i‖ ≤ δ)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hF : ∀ y, ‖f y‖ ≤ 1) :
    ‖(∫ y, f y ∂Measure.pi μ) - ∫ y, f y ∂Measure.pi ν‖ ≤ n * δ := by
  induction n with
  | zero =>
    have h : μ = ν := Subsingleton.elim _ _
    simp [h]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    let g : ℝ × (Fin n → ℝ) → ℝ := f ∘ e.symm
    let α := Measure.pi (fun i : Fin n => μ i.succ)
    let β := Measure.pi (fun i : Fin n => ν i.succ)
    have hg : Measurable g := hf.comp e.symm.measurable
    have hG (w : ℝ × (Fin n → ℝ)) : ‖g w‖ ≤ 1 := hF _
    have hα : α univ ≤ 1 := by
      change Measure.pi (fun i : Fin n => μ i.succ) univ ≤ 1
      rw [Measure.pi_univ]
      exact Finset.prod_le_one (fun i _ => hμ i.succ)
    have hβ : β univ ≤ 1 := by
      change Measure.pi (fun i : Fin n => ν i.succ) univ ≤ 1
      rw [Measure.pi_univ]
      exact Finset.prod_le_one (fun i _ => hν i.succ)
    have hμF : Integrable g ((μ 0).prod α) :=
      (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ hG)
    have hνF : Integrable g ((ν 0).prod β) :=
      (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ hG)
    have hμInt : (∫ y, f y ∂Measure.pi μ) = ∫ x, ∫ y, g (x,y) ∂α ∂μ 0 := by
      rw [← (measurePreserving_piFinSuccAbove μ 0).symm.integral_comp' f]
      exact integral_prod g hμF
    have hνInt : (∫ y, f y ∂Measure.pi ν) = ∫ x, ∫ y, g (x,y) ∂β ∂ν 0 := by
      rw [← (measurePreserving_piFinSuccAbove ν 0).symm.integral_comp' f]
      exact integral_prod g hνF
    let A (x : ℝ) := ∫ y, g (x,y) ∂α
    let B (x : ℝ) := ∫ y, g (x,y) ∂β
    have hA : Measurable A := hg.stronglyMeasurable.integral_prod_right'.measurable
    have hB : Measurable B := hg.stronglyMeasurable.integral_prod_right'.measurable
    have hAn (x : ℝ) : ‖A x‖ ≤ 1 := norm_integral_subprobability_le α hα zero_le_one (fun _ => hG _)
    have hBn (x : ℝ) : ‖B x‖ ≤ 1 := norm_integral_subprobability_le β hβ zero_le_one (fun _ => hG _)
    have hI₁ : Integrable A (ν 0) :=
      (integrable_const (1 : ℝ)).mono' hA.aestronglyMeasurable (ae_of_all _ hAn)
    have hI₂ : Integrable B (ν 0) :=
      (integrable_const (1 : ℝ)).mono' hB.aestronglyMeasurable (ae_of_all _ hBn)
    have hAB (x : ℝ) : ‖A x - B x‖ ≤ n * δ :=
      ih (fun i => μ i.succ) (fun i => ν i.succ) (fun i => hμ i.succ)
        (fun i => hν i.succ) (fun i => hNear i.succ) (fun y => g (x,y))
        (hg.comp (measurable_const.prodMk measurable_id)) (fun _ => hG _)
    have hBound : ‖(∫ x, A x ∂ν 0) - ∫ x, B x ∂ν 0‖ ≤ n * δ := by
      rw [← integral_sub hI₁ hI₂]
      exact norm_integral_subprobability_le (ν 0) (hν 0) (by positivity) hAB
    rw [hμInt,hνInt]
    change ‖(∫ x, A x ∂μ 0) - ∫ x, B x ∂ν 0‖ ≤ (n+1 : ℕ) * δ
    calc
      _ ≤ ‖(∫ x, A x ∂μ 0) - ∫ x, A x ∂ν 0‖ +
          ‖(∫ x, A x ∂ν 0) - ∫ x, B x ∂ν 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ + n * δ := add_le_add (hNear 0 A hA hAn) hBound
      _ = _ := by push_cast; ring

private theorem norm_chamberAlternatingExtension_le_one {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (hF : ∀ z, ‖f z‖ ≤ 1) (y : Fin n → ℝ) :
    ‖chamberAlternatingExtension f y‖ ≤ 1 := by
  classical
  by_cases h : ∃ σ : Equiv.Perm (Fin n), StrictMono (y ∘ σ)
  · obtain ⟨σ,hσ⟩ := h
    have he := chamberAlternatingExtension_coordinatePerm f σ.symm (y ∘ σ)
    have hy : (y ∘ σ) ∘ σ.symm = y := by ext i; simp
    rw [hy,chamberAlternatingExtension_eq f hσ] at he
    have hs : ‖((Equiv.Perm.sign σ.symm : ℤ) : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h | h <;> simp [h]
    rw [he,norm_mul,hs,one_mul]
    exact hF _
  · have he : chamberAlternatingExtension f y = 0 := by
      apply Finset.sum_eq_zero
      intro σ _
      have hn : y ∘ σ ∉ strictChamber n := fun hs => h ⟨σ,hs⟩
      simp [Set.indicator_of_notMem hn]
    simp [he]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c} {n : ℕ}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)
  (p : (I × ScalarPositiveTime) → ℝ → ℝ)
  (hp : Measurable (uncurry p)) (hp0 : ∀ q z, 0 ≤ p q z)
  (hRows : ∀ q, Integrable (p q) volume ∧
    F.kernel R (q.1,q.2.val) = volume.withDensity (fun z => ENNReal.ofReal (p q z)))

include hp hp0 hRows in
/-- Apply the signed chamber antisymmetrisation to the actual independent
scalar marginal laws. Both signs and the strict chamber remain literal. -/
theorem integral_lifetimeKMPositiveKernel_eq_alternating
    (hc : c ∈ I) (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (q : interiorStrictChamber I n × ScalarPositiveTime)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ z, ‖f z‖ ≤ C) :
    (∫ z, f z ∂lifetimeKMPositiveKernel p q) =
    ∫ z, chamberAlternatingExtension f z
      ∂Measure.pi (fun i => F.kernel R (⟨q.1.val i,q.1.property.2 i⟩,q.2.val)) := by
  let x (i : Fin n) : I := ⟨q.1.val i,q.1.property.2 i⟩
  let d := realStartDensity p q.2
  have he (i : Fin n) : d (q.1.val i) = p (x i,q.2) :=
    funext (realStartDensity_of_mem p q.2 (x i))
  have hm (i : Fin n) : Measurable (d (q.1.val i)) :=
    (measurable_realStartDensity_slice R.isOpen.measurableSet p hp q.2).of_uncurry_left
  have hnn (i : Fin n) (y : ℝ) : 0 ≤ d (q.1.val i) y := realStartDensity_nonneg p hp0 _ _ _
  have hInt (i : Fin n) : Integrable (d (q.1.val i)) volume := (he i).symm ▸ (hRows (x i,q.2)).1
  let k (i : Fin n) := F.kernel R (x i,q.2.val)
  let _ (i : Fin n) : IsFiniteMeasure (k i) := ⟨(F.kernel_mass_le_one R _).trans_lt ENNReal.one_lt_top⟩
  have hk (i : Fin n) : k i = volume.withDensity (fun z => ENNReal.ofReal (d (q.1.val i) z)) := by
    simp only [he,k]
    exact (hRows (x i,q.2)).2
  have hEq := integral_alternating_of_killed_scalar_rows volume d q.1.val k hm hnn hInt hk f hf C hC hF
  rw [lifetimeKMPositiveKernel_apply p R.isOpen.measurableSet hp]
  let M := (Measure.pi (fun _ : Fin n => volume)).restrict (strictChamber n)
  have hD : Measurable (lifetimeKMPositiveDensity p q) :=
    (measurable_lifetimeKMPositiveDensity p R.isOpen.measurableSet hp).of_uncurry_left
  have hPos : 0 ≤ᵐ[M] determinantKernel d q.1.val :=
    (lifetimeKMPositiveKernel_properties_of_regular p F R hc hnull hp hp0 (fun z => (hRows z).2) q).1
  change (∫ z, f z ∂M.withDensity _) = ∫ z, chamberAlternatingExtension f z ∂Measure.pi k
  rw [integral_withDensity_eq_integral_toReal_smul hD (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)), hEq]
  apply integral_congr_ae
  filter_upwards [hPos] with z hz
  change (ENNReal.ofReal (determinantKernel d q.1.val z)).toReal * f z =
    determinantKernel d q.1.val z * f z
  rw [ENNReal.toReal_ofReal hz]

include hp hp0 hRows in
/-- The actual positive-time chamber rows vary jointly in start and time,
uniformly over bounded measurable tests of norm at most one. -/
theorem lifetimeKMPositiveKernel_uniform_test_continuity
    (hc : c ∈ I) (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (q : interiorStrictChamber I n × ScalarPositiveTime) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 q, ∀ f : (Fin n → ℝ) → ℝ, Measurable f → (∀ z, ‖f z‖ ≤ 1) →
      ‖(∫ z, f z ∂lifetimeKMPositiveKernel p r) -
        ∫ z, f z ∂lifetimeKMPositiveKernel p q‖ < ε := by
  let δ : ℝ := ε / ((n : ℝ)+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδε : (n : ℝ)*δ < ε := by
    rw [show ε = ((n : ℝ)+1)*δ by dsimp [δ]; field_simp]
    gcongr
    linarith
  let X (r : interiorStrictChamber I n × ScalarPositiveTime) (i : Fin n) : I :=
    ⟨r.1.val i,r.1.property.2 i⟩
  let φ (i : Fin n) (r : interiorStrictChamber I n × ScalarPositiveTime) : I × ℝ≥0 :=
    (X r i,r.2.val)
  have hφ (i : Fin n) : Continuous (φ i) :=
    ((((continuous_apply i).comp continuous_subtype_val).comp continuous_fst).subtype_mk _).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hClose (i : Fin n) : ∀ᶠ r in 𝓝 q, ∀ g : ℝ → ℝ, Measurable g → (∀ z, ‖g z‖ ≤ 1) →
      ‖(∫ z, g z ∂F.kernel R (φ i r)) - ∫ z, g z ∂F.kernel R (φ i q)‖ < δ :=
    (hφ i).continuousAt (F.kernel_uniform_test_continuity_startTime R hNull
      (X q i) q.2.property δ hδ)
  filter_upwards [eventually_all.mpr hClose] with r hr
  intro f hf hb
  have hnull (N : Set Ω) (_ : MeasurableSet N) (hn : P N=0) := hNull N hn
  rw [integral_lifetimeKMPositiveKernel_eq_alternating F R p hp hp0 hRows hc hnull r f hf zero_le_one hb,
    integral_lifetimeKMPositiveKernel_eq_alternating F R p hp hp0 hRows hc hnull q f hf zero_le_one hb]
  let μ (i : Fin n) := F.kernel R (φ i r)
  let ν (i : Fin n) := F.kernel R (φ i q)
  let _ (i : Fin n) : IsFiniteMeasure (μ i) :=
    ⟨(F.kernel_mass_le_one R _).trans_lt ENNReal.one_lt_top⟩
  let _ (i : Fin n) : IsFiniteMeasure (ν i) :=
    ⟨(F.kernel_mass_le_one R _).trans_lt ENNReal.one_lt_top⟩
  exact (norm_integral_pi_sub_le μ ν (fun i => F.kernel_mass_le_one R (φ i r))
    (fun i => F.kernel_mass_le_one R (φ i q)) hδ.le (fun i g hg hG => (hr i g hg hG).le)
      (chamberAlternatingExtension f) (measurable_chamberAlternatingExtension hf)
      (norm_chamberAlternatingExtension_le_one f hb)).trans_lt hδε

include hp hp0 hRows in
/-- The actual chamber laws concentrate in every open neighbourhood of a
strict interior start, jointly in start and time as time tends to zero. -/
theorem eventually_one_sub_lt_lifetimeKMInteriorAllTimeKernel_real_of_open
    (hc : c ∈ I) (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (x : interiorStrictChamber I n) {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hxU : x.val ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : interiorStrictChamber I n × ℝ≥0 in 𝓝 (x,0),
      1-ε < (lifetimeKMInteriorAllTimeKernel p R.isOpen r).real (Subtype.val ⁻¹' U) := by
  let X := interiorStrictChamber I n
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp
    ((hU.inter (isOpen_strictChamber n)).mem_nhds ⟨hxU,x.property.1⟩)
  let V := Metric.ball x.val δ
  have hV : MeasurableSet V := Metric.isOpen_ball.measurableSet
  have hVU : V ⊆ U := hBall.trans inter_subset_left
  have hVS : V ⊆ strictChamber n := hBall.trans inter_subset_right
  let phi (i : Fin n) (r : X × ℝ≥0) : I × ℝ≥0 := (⟨r.1.val i,r.1.property.2 i⟩,r.2)
  let μ (r : X × ℝ≥0) (i : Fin n) := F.kernel R (phi i r)
  have hm (r : X × ℝ≥0) (i : Fin n) : μ r i univ ≤ 1 := F.kernel_mass_le_one R _
  let _ (r : X × ℝ≥0) (i : Fin n) : IsFiniteMeasure (μ r i) := ⟨(hm r i).trans_lt ENNReal.one_lt_top⟩
  have hlim (i : Fin n) : Tendsto (fun r => (μ r i).real (Metric.ball (x.val i) δ)) (𝓝 (x,0)) (𝓝 1) := by
    have hphi : Continuous (phi i) :=
      ((((continuous_apply i).comp continuous_subtype_val).comp continuous_fst).subtype_mk _).prodMk
        continuous_snd
    apply Metric.tendsto_nhds.mpr
    intro η hη
    have he := hphi.continuousAt (F.eventually_one_sub_lt_kernel_real_of_open R (phi i (x,0)).1
      Metric.isOpen_ball (Metric.mem_ball_self hδ) hη)
    filter_upwards [he] with r hr
    have hM : (μ r i).real (Metric.ball (x.val i) δ) ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans (hm r i))).trans_eq ENNReal.toReal_one
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hM)]
    change 1-η < (μ r i).real (Metric.ball (x.val i) δ) at hr
    linarith only [hr]
  have hProd : Tendsto (fun r => (Measure.pi (μ r)).real V) (𝓝 (x,0)) (𝓝 1) := by
    have he (r : X × ℝ≥0) : (Measure.pi (μ r)).real V =
        ∏ i, (μ r i).real (Metric.ball (x.val i) δ) := by
      rw [measureReal_def, Measure.pi_ball (μ r) x.val hδ, ENNReal.toReal_prod]
      rfl
    simp_rw [he]
    simpa using (tendsto_finsetProd Finset.univ (fun i _ => hlim i))
  have hz : ∀ᶠ r : X × ℝ≥0 in 𝓝 (x,0), r.1.val ∈ U :=
    (continuous_subtype_val.comp continuous_fst).continuousAt (hU.mem_nhds hxU)
  filter_upwards [hProd (Ioi_mem_nhds (show 1-ε/2 < (1 : ℝ) by linarith)),hz] with r hr hrU
  by_cases ht : r.2 = 0
  · rcases r with ⟨y,t⟩
    change t = 0 at ht
    subst t
    change y.val ∈ U at hrU
    rw [lifetimeKMInteriorAllTimeKernel_apply_zero, measureReal_def,
      Measure.dirac_apply_of_mem (show y ∈ Subtype.val ⁻¹' U from hrU), ENNReal.toReal_one]
    linarith
  let t : ScalarPositiveTime := ⟨r.2,pos_iff_ne_zero.mpr ht⟩
  let q : X × ScalarPositiveTime := (r.1,t)
  have hMap := lifetimeKMInteriorPositiveKernel_map p R.isOpen q
    (lifetimeKMPositiveKernel_properties_of_regular p F R hc hnull hp hp0 (fun z => (hRows z).2) q).2.2
  have hMeas : MeasurableSet U := hU.measurableSet
  have hEq : (lifetimeKMInteriorAllTimeKernel p R.isOpen r).real (Subtype.val ⁻¹' U) =
      (lifetimeKMPositiveKernel p q).real U := by
    rw [show r = (r.1,t.val) from rfl, lifetimeKMInteriorAllTimeKernel_apply_pos, ← hMap]
    simp only [measureReal_def, Measure.map_apply measurable_subtype_coe hMeas]
    rfl
  rw [hEq]
  let f : (Fin n → ℝ) → ℝ := U.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hMeas
  have hb (z : Fin n → ℝ) : ‖f z‖ ≤ 1 := by by_cases hz : z ∈ U <;> simp [f,hz]
  have hInt : (∫ z, f z ∂lifetimeKMPositiveKernel p q) = (lifetimeKMPositiveKernel p q).real U := by
    rw [show f = U.indicator (fun _ => (1 : ℝ)) by rfl, integral_indicator hMeas,
      integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ]
    rfl
  rw [← hInt, integral_lifetimeKMPositiveKernel_eq_alternating F R p hp hp0 hRows
    hc hnull q f hf zero_le_one hb]
  let ν := Measure.pi (μ r)
  let G := chamberAlternatingExtension f
  change 1-ε < ∫ z, G z ∂ν
  have hMass : ν.real univ ≤ 1 := by
    have hs : ν univ ≤ 1 := by
      change (Measure.pi (μ r)) univ ≤ 1
      rw [Measure.pi_univ]
      exact Finset.prod_le_one (fun i _ => hm r i)
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hs
  have hG : Integrable G ν := (integrable_const (1 : ℝ)).mono'
    (measurable_chamberAlternatingExtension hf).aestronglyMeasurable
    (ae_of_all _ (norm_chamberAlternatingExtension_le_one f hb))
  have hOn : (∫ z in V, G z ∂ν) = ν.real V := by
    rw [show (∫ z in V, G z ∂ν) = ∫ _z in V, (1 : ℝ) ∂ν by
      apply setIntegral_congr_fun hV
      intro z hz
      exact (chamberAlternatingExtension_eq f (hVS hz)).trans (indicator_of_mem (hVU hz) _)]
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ]
    rfl
  have hOff : ‖∫ z in Vᶜ, G z ∂ν‖ ≤ ν.real Vᶜ := by
    have h := norm_integral_le_of_norm_le_const (μ := ν.restrict Vᶜ)
      (ae_of_all _ (norm_chamberAlternatingExtension_le_one f hb))
    simpa only [one_mul, measureReal_def, Measure.restrict_apply_univ] using h
  rw [← integral_add_compl hV hG, hOn]
  have hh := measureReal_add_measureReal_compl (μ := ν) hV
  have hL := neg_le_of_abs_le (show |∫ z in Vᶜ, G z ∂ν| ≤ ν.real Vᶜ from hOff)
  change 1-ε/2 < ν.real V at hr
  linarith only [hr, hh, hMass, hL]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
