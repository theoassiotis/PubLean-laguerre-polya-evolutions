module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryReflectedRegulators
public import InterlacingDiffusions.Stochastic.ReflectedScalarLamperti

/-! The compact reflected scale path satisfies the source-coordinate SDER.
Its two regulators are rescaled by the inverse derivative at their walls. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open InterlacingDiffusions.Reflection
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l x u C c : ℝ}
  (F : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x u C c)

local notation "s" => scalarScalePrimitive a b c 1

private theorem inverse_source_coefficients (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hseg : Icc A C ⊆ I) {z : ℝ} (hz : z ∈ Icc A C) :
    0 < deriv F.model.inverse (s z) ∧
    deriv F.model.inverse (s z) * F.model.noise (s z) = Real.sqrt (2 * a z) ∧
    (1 / 2 : ℝ) * iteratedDeriv 2 F.model.inverse (s z) * F.model.noise (s z)^2 = b z := by
  have hk : (0 : ℝ) < 1 := by norm_num
  have hzI := hseg hz
  have hAC := hz.1.trans hz.2
  have hm := (R.scalePrimitive_strictMonoOn hc hk).monotoneOn.mono hseg
  have hsz : s z ∈ Icc (s A) (s C) :=
    ⟨hm ⟨le_rfl, hAC⟩ hz hz.1, hm hz ⟨hAC, le_rfl⟩ hz.2⟩
  have hN : F.model.noise (s z) = scalarScaleDensity a b c 1 z * Real.sqrt (2 * a z) := by
    simpa only [R.scaleInverse_scale hc hk hzI] using F.model.noise_eq _ hsz
  have hσ : 0 < Real.sqrt (2 * a z) :=
    Real.sqrt_pos_of_pos (mul_pos (by norm_num) (R.positive z hzI))
  have hNpos : 0 < F.model.noise (s z) := hN ▸ mul_pos (scalarScaleDensity_pos a b c hk z) hσ
  have hInvN : deriv F.model.inverse (s z) * F.model.noise (s z) = Real.sqrt (2 * a z) := by
    rw [(F.model.inverse_eq _ hsz).deriv_eq, hN]
    exact R.inverseScale_noise hc hk hzI
  refine ⟨pos_of_mul_pos_left (hInvN.symm ▸ hσ) hNpos.le, hInvN, ?_⟩
  have hg := F.model.scale_pullback_generator R hc hseg id contDiff_id hz
  simpa [iteratedDeriv_succ, iteratedDeriv_one, scalarDiffusionGenerator, deriv_id''] using hg

set_option maxHeartbeats 1500000 in
/-- In the original coordinate the actual compact reflected path has drift
`b`, noise `sqrt (2 * a)`, and Stieltjes regulators supported at its walls. -/
theorem exists_source_reflectedPrefixEquation_with_regulator_agreement (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (T : ℝ≥0) :
    ∃ S : ReflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      (scalarConstantWall l) (scalarConstantWall u) (fun _ => T), S.path = F.path ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        S.lowerPush ω t = deriv F.model.inverse (s l) * F.reflected.lowerPush t ω ∧
        S.upperPush ω t = deriv F.model.inverse (s u) * F.reflected.upperPush t ω) ∧
      StronglyAdapted ℱ (fun t ω => S.lowerPush ω t) ∧
      StronglyAdapted ℱ (fun t ω => S.upperPush ω t) ∧
      (∀ ω, S.lowerPush ω 0 = 0 ∧ S.upperPush ω 0 = 0) := by
  let g := F.model.inverse
  let Y := F.reflected.path
  let K : ℝ≥0 → Ω → ℝ := fun t ω => F.model.noise (Y t ω)
  let X := F.path
  let Jg : ℝ≥0 → Ω → ℝ := fun t ω => deriv g (Y t ω) * K t ω
  let Dg : ℝ≥0 → Ω → ℝ := fun t ω => (1 / 2 : ℝ) * iteratedDeriv 2 g (Y t ω) * K t ω ^ 2
  have hsmall : Icc l u ⊆ Icc A C := Icc_subset_Icc hAl.le huC.le
  have hI := hsmall.trans hseg
  have hk : (0 : ℝ) < 1 := by norm_num
  have hl : l ∈ Icc l u := ⟨le_rfl,hlu.le⟩
  have hu : u ∈ Icc l u := ⟨hlu.le,le_rfl⟩
  have hs := R.scalePrimitive_strictMonoOn hc hk (hI hl) (hI hu) hlu
  have hY := F.scale_path_regular hs
  have hX := F.path_regular R hc hAl hlu huC hseg
  have hdf : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using F.model.smooth.continuous_iteratedDeriv 1 (by norm_num)
  have hddf : Continuous (iteratedDeriv 2 g) := F.model.smooth.continuous_iteratedDeriv' 2
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    hY.mono fun _ hw => F.model.lip.continuous.comp hw.1
  have hKa : StronglyAdapted ℱ K :=
    fun t => F.model.lip.continuous.comp_stronglyMeasurable (F.reflected.adapted t)
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (F.model.D : ℝ) :=
    Eventually.of_forall fun ω t => F.model.bound (Y t ω)
  have hJa : StronglyAdapted ℱ Jg :=
    fun t => (hdf.comp_stronglyMeasurable (F.reflected.adapted t)).mul (hKa t)
  have hJc : ∀ᵐ ω ∂P, Continuous (Jg · ω) := by
    filter_upwards [hY,hKc] with ω hYω hKω
    exact (hdf.comp hYω.1).mul hKω
  have hDa : StronglyAdapted ℱ Dg := fun t =>
    (stronglyMeasurable_const.mul (hddf.comp_stronglyMeasurable (F.reflected.adapted t))).mul
      ((hKa t).pow 2)
  have hDc : ∀ᵐ ω ∂P, Continuous (Dg · ω) := by
    filter_upwards [hY,hKc] with ω hYω hKω
    exact (continuous_const.mul (hddf.comp hYω.1)).mul (hKω.pow 2)
  have hExact : ∀ᵐ ω ∂P, ∀ t, Jg t ω = Real.sqrt (2 * a (X t ω)) ∧ Dg t ω = b (X t ω) := by
    filter_upwards [hY] with ω hYω t
    obtain ⟨z, hz, he⟩ : Y t ω ∈ s '' Icc l u := by
      rw [R.scalePrimitive_image_segment hc hk hlu.le hI]
      exact hYω.2 t
    have hXz : X t ω = z := by
      change g (Y t ω) = z
      rw [← he]
      exact F.model.inverse_scale_on_compact R hc hseg (hsmall hz)
    simpa only [Jg, Dg, K, ← he, hXz] using (F.inverse_source_coefficients R hc hseg (hsmall hz)).2
  obtain ⟨N, hNa, _, hNc, _, hNI⟩ := exists_global_bounded_ito_terminal hB ℱ hBa hind
    K hKa hKc F.model.D hKb
  obtain ⟨n, hn⟩ := scalarConstantWall_clock_covers (Ω := Ω) hs
    (compactWallNormBound (s l) (s u)) T
  let S := F.reflected.prefix_data n
  let W (t : ℝ≥0) (ω : Ω) : ℝ := s x + N t ω + (S.lowerPush ω t - S.upperPush ω t)
  have hWa : StronglyAdapted ℱ W :=
    fun t => (stronglyMeasurable_const.add (hNa t)).add (S.regulator_adapted t)
  have hWc : ∀ᵐ ω ∂P, Continuous (W · ω) := by
    filter_upwards [hNc, S.continuous_lower, S.continuous_upper] with ω hN hL hU
    exact (continuous_const.add hN).add (hL.sub hU)
  have hN₀ : N 0 =ᵐ[P] (fun _ => 0) := by
    obtain ⟨H, hH, hNH⟩ := hNI 0
    exact hNH.trans (ito_terminal_cutoff_zero hB.toIsPreBrownianReal ℱ hBa hind _ H hH)
  have hW₀ : W 0 =ᵐ[P] (fun _ => s x) := by
    filter_upwards [hN₀, S.lower_zero, S.upper_zero] with ω hN hL hU
    simp only [W, hN, hL, hU, add_zero, sub_self]
  have hAgree : ∀ᵐ ω ∂P, ∀ t ≤ T, S.path t ω = Y t ω :=
    (F.reflected.path_agreement n).mono fun ω hω t ht => hω t (ht.trans (hn ω))
  have hlocal := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind S.noise
    S.noise_adapted S.noise_continuous K hKa hKc F.model.D hKb N hNc hNI
  have hWP : ∀ᵐ ω ∂P, ∀ t ≤ T, W t ω = Y t ω := by
    filter_upwards [S.integral_equation, S.noise_prefix, S.drift_prefix, hAgree, hlocal] with
      ω hEquation hNoise hDrift hEq hLoc t ht
    have hK (r : ℝ≥0) (hr : r ≤ T) : S.noise r ω = K r ω := by
      change S.noise r ω = F.model.noise (Y r ω)
      rw [hNoise r (hr.trans (hn ω)), hEq r hr]
    have hD : (∫ r in Ioc (0 : ℝ) (t : ℝ), S.drift r.toNNReal ω) = 0 := by
      refine Eq.trans ?_ (integral_zero (μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))) ℝ ℝ)
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      exact hDrift r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (ht.trans (hn ω)))
    have he := hEquation t (ht.trans (hn ω))
    have hY₀ : Y 0 ω = s x := F.reflected.initial ω
    rw [hD, hEq t ht, hEq 0 bot_le, hY₀, hLoc T hK t ht] at he
    dsimp only [W]
    linarith only [he]
  let Z : ℝ≥0 → Ω → ℝ := fun _ _ => 0
  have hZI : ∀ᵐ ω ∂P, ∀ v t, IntervalIntegrable (fun r : ℝ => Z r.toNNReal ω) volume v t :=
    Eventually.of_forall fun _ v t => continuous_const.intervalIntegrable v t
  have hWI (t : ℝ≥0) : ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand K t ∧
      (fun ω => W t ω - W 0 ω - (∫ r in Ioc (0 : ℝ) (t : ℝ), Z r.toNNReal ω) -
        (S.lowerPush ω t - S.upperPush ω t)) =ᵐ[P]
          itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H := by
    obtain ⟨H, hH, hNH⟩ := hNI t
    refine ⟨H, hH, ?_⟩
    filter_upwards [hW₀,hNH] with ω h0 hN
    rw [h0, ← hN]
    simp only [Z, integral_zero]
    dsimp only [W]
    ring
  obtain ⟨M, _, _, hMc, _, hMI, hItô⟩ := scalar_ito_C2_bounded_finiteVariation_continuous
    hB ℱ hBa hind W Z K hWa hWc hZI hKa hKc F.model.D hKb S.lowerPush S.upperPush
    S.continuous_lower S.continuous_upper S.lower_zero S.upper_zero S.regulator_adapted hWI
    g F.model.smooth F.model.C₁ F.model.C₂
    (Eventually.of_forall fun ω t => F.model.first_bound (W t ω))
    (Eventually.of_forall fun ω t => F.model.second_bound (W t ω))
  let Jw : ℝ≥0 → Ω → ℝ := fun t ω => deriv g (W t ω) * K t ω
  have hJwa : StronglyAdapted ℱ Jw := fun t => (hdf.comp_stronglyMeasurable (hWa t)).mul (hKa t)
  have hJwc : ∀ᵐ ω ∂P, Continuous (Jw · ω) := by
    filter_upwards [hWc,hKc] with ω hWω hKω
    exact (hdf.comp hWω).mul hKω
  have hJwb : ∀ᵐ ω ∂P, ∀ t, ‖Jw t ω‖ ≤ ((F.model.C₁ * F.model.D : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => by
      simpa only [Jw,norm_mul,NNReal.coe_mul] using
        mul_le_mul (F.model.first_bound (W t ω)) (F.model.bound (Y t ω))
          (norm_nonneg _) F.model.C₁.coe_nonneg
  have hMlocal := continuousLocalIto_prefix_bounded_agreement hB ℱ hBa hind Jg hJa hJc
    Jw hJwa hJwc (F.model.C₁ * F.model.D) hJwb M hMc hMI
  obtain ⟨L, U, hFreeze, hLa, hUa, hLU⟩ := S.exists_adapted_frozen_regulators hnull hs T hn
  let α : ℝ≥0 := (deriv g (s l)).toNNReal
  let β : ℝ≥0 := (deriv g (s u)).toNNReal
  have hα : (α : ℝ) = deriv g (s l) :=
    Real.coe_toNNReal _ (F.inverse_source_coefficients R hc hseg (hsmall hl)).1.le
  have hβ : (β : ℝ) = deriv g (s u) :=
    Real.coe_toNNReal _ (F.inverse_source_coefficients R hc hseg (hsmall hu)).1.le
  let Lg (ω : Ω) := α • L ω
  let Ug (ω : Ω) := β • U ω
  have hLga : StronglyAdapted ℱ (fun t ω => Lg ω t) := fun t =>
    (stronglyMeasurable_const.mul (hLa t))
  have hUga : StronglyAdapted ℱ (fun t ω => Ug ω t) := fun t =>
    (stronglyMeasurable_const.mul (hUa t))
  have hLcontact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(Lg ω).measure.restrict (Iic T), X t ω = l := by
    filter_upwards [hAgree, hFreeze, S.lower_contact] with ω hA hF hS
    have hS' := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hn ω)) hS
    rw [show Lg ω = α • stoppedStieltjes (S.lowerPush ω) T from congrArg (α • ·) hF.1,
      StieltjesFunction.measure_smul, Measure.restrict_smul, stoppedStieltjes_measure,
      Measure.restrict_restrict measurableSet_Iic, inter_self]
    refine Measure.ae_smul_measure ?_ α
    filter_upwards [hS',ae_restrict_mem measurableSet_Iic] with t ht hm
    change g (Y t ω) = l
    rw [← hA t hm, show S.path t ω = s l from ht]
    exact F.model.inverse_scale_on_compact R hc hseg (hsmall hl)
  have hUcontact : ∀ᵐ ω ∂P, ∀ᵐ t ∂(Ug ω).measure.restrict (Iic T), X t ω = u := by
    filter_upwards [hAgree, hFreeze, S.upper_contact] with ω hA hF hS
    have hS' := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hn ω)) hS
    rw [show Ug ω = β • stoppedStieltjes (S.upperPush ω) T from congrArg (β • ·) hF.2,
      StieltjesFunction.measure_smul, Measure.restrict_smul, stoppedStieltjes_measure,
      Measure.restrict_restrict measurableSet_Iic, inter_self]
    refine Measure.ae_smul_measure ?_ β
    filter_upwards [hS',ae_restrict_mem measurableSet_Iic] with t ht hm
    change g (Y t ω) = u
    rw [← hA t hm, show S.path t ω = s u from ht]
    exact F.model.inverse_scale_on_compact R hc hseg (hsmall hu)
  have hLzero (ω : Ω) : Lg ω 0 = 0 := by
    change (α : ℝ) * L ω 0 = 0
    rw [(hLU ω).2.2.1, mul_zero]
  have hUzero (ω : Ω) : Ug ω 0 = 0 := by
    change (β : ℝ) * U ω 0 = 0
    rw [(hLU ω).2.2.2, mul_zero]
  refine ⟨{
    path := X
    noise := Jg
    drift := Dg
    lowerPush := Lg
    upperPush := Ug
    adapted := F.path_adapted
    continuous_path := hX.mono fun _ h => h.1
    continuous_lower := Eventually.of_forall fun ω => continuous_const.mul (hLU ω).1
    continuous_upper := Eventually.of_forall fun ω => continuous_const.mul (hLU ω).2.1
    lower_zero := Eventually.of_forall hLzero
    upper_zero := Eventually.of_forall hUzero
    regulator_adapted := fun t => (hLga t).sub (hUga t)
    lower_bound := hX.mono fun _ h t _ => (h.2 t).1
    upper_bound := hX.mono fun _ h t _ => (h.2 t).2
    lower_contact := hLcontact
    upper_contact := hUcontact
    noise_adapted := hJa
    noise_continuous := hJc
    drift_adapted := hDa
    drift_continuous := hDc
    drift_integrable := hDc.mono fun _ h v t => (h.comp continuous_real_toNNReal).intervalIntegrable v t
    noise_prefix := hExact.mono fun _ h t _ => (h t).1
    drift_prefix := hExact.mono fun _ h t _ => (h t).2
    integral_equation := ?_ }, rfl, ?_, hLga, hUga, fun ω => ⟨hLzero ω, hUzero ω⟩⟩
  · filter_upwards [hItô, hMlocal, hWP, hAgree, hFreeze, S.lower_zero, S.upper_zero,
      S.lower_contact, S.upper_contact] with ω hIto hM hW hA hF hL0 hU0 hLC hUC t ht
    have hEq (v : ℝ≥0) (hv : v ≤ T) : W v ω = S.path v ω := (hW v hv).trans (hA v hv).symm
    have hLI := wall_integral_eq_push (S.lowerPush ω) (S.path · ω) (W · ω) (deriv g) (s l) ht hL0 hEq
      (ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hn ω)) hLC)
    have hUI := wall_integral_eq_push (S.upperPush ω) (S.path · ω) (W · ω) (deriv g) (s u) ht hU0 hEq
      (ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr (hn ω)) hUC)
    have hLS : Lg ω t = deriv g (s l) * S.lowerPush ω t := by
      change (α : ℝ) * L ω t = _
      rw [hα,hF.1,stoppedStieltjes_apply,min_eq_left ht]
    have hUS : Ug ω t = deriv g (s u) * S.upperPush ω t := by
      change (β : ℝ) * U ω t = _
      rw [hβ,hF.2,stoppedStieltjes_apply,min_eq_left ht]
    have hD : (∫ r in Ioc (0 : ℝ) (t : ℝ), Dg r.toNNReal ω) =
        (1 / 2 : ℝ) * ∫ r in Ioc (0 : ℝ) (t : ℝ), iteratedDeriv 2 g (W r.toNNReal ω) * K r.toNNReal ω ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      have hrT : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
      simp only [Dg,hW _ hrT,mul_assoc]
    have he := hIto t
    rw [hW t ht, hW 0 bot_le, hLI, hUI, ← hD, ← hLS, ← hUS] at he
    simp only [Z,mul_zero,integral_zero,add_zero] at he
    rw [hM T (fun v hv => by simp only [Jg,Jw,hW v hv]) t ht]
    change g (Y t ω) - g (Y 0 ω) - (∫ r in Ioc (0 : ℝ) (t : ℝ), Dg r.toNNReal ω) -
      (Lg ω t - Ug ω t) = M t ω
    linarith only [he]
  · filter_upwards [hFreeze, F.reflected.lower_agreement n, F.reflected.upper_agreement n]
      with ω hF hL hU t ht
    constructor
    · change (α : ℝ) * L ω t = _
      rw [hα, hF.1, stoppedStieltjes_apply, min_eq_left ht, hL t (ht.trans (hn ω))]
    · change (β : ℝ) * U ω t = _
      rw [hβ, hF.2, stoppedStieltjes_apply, min_eq_left ht, hU t (ht.trans (hn ω))]

/-- The actual source-coordinate path gives the reflected SDE through every
prescribed deterministic horizon. -/
theorem exists_source_reflectedPrefixEquation (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ I) (hAl : A < l) (hlu : l < u) (huC : u < C) (hseg : Icc A C ⊆ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (T : ℝ≥0) :
    ∃ S : ReflectedPrefixEquation P B hB ℱ hBa hind (fun z => Real.sqrt (2 * a z)) b
      (scalarConstantWall l) (scalarConstantWall u) (fun _ => T), S.path = F.path := by
  obtain ⟨S,hPath,_,_,_,_⟩ :=
    F.exists_source_reflectedPrefixEquation_with_regulator_agreement R hc hAl hlu huC hseg hnull T
  exact ⟨S,hPath⟩

end InterlacingDiffusions.Stochastic.ScalarCompactReflectedScaleFamily
