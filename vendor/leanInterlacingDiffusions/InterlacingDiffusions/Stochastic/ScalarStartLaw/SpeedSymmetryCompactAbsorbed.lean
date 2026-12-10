module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitResolvent

/-! The conservative absorbed compact path keeps its actual endpoint atom
in the discounted resolvent. The positive-discount boundary value is the
terminal forcing divided by the discount. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology Interval
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Remove deterministic observation caps with a uniform compact path
bound and an integrable positive exponential discount. -/
theorem scalarDiscountOccupation_top_integrable_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    {J : Set ℝ} (hJ : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ J) {rate : ℝ} (hRate : 0 < rate)
    (f : ℝ → ℝ) (hf : ContinuousOn f J) (D : ℝ≥0) (hD : ∀ z ∈ J, ‖f z‖ ≤ (D : ℝ))
    (hcap : ∀ n, Integrable (fun ω =>
      scalarDiscountOccupation (fun t => X t ω) (scalarInteriorHorizon n) rate f) P) :
    Integrable (fun ω => scalarDiscountOccupation (fun t => X t ω) ⊤ rate f) P ∧
    Tendsto (fun n => ∫ ω, scalarDiscountOccupation (fun t => X t ω)
      (scalarInteriorHorizon n) rate f ∂P) atTop
      (𝓝 (∫ ω, scalarDiscountOccupation (fun t => X t ω) ⊤ rate f ∂P)) := by
  let M := ∫ r in Ioi (0 : ℝ), Real.exp (-rate * r) * (D : ℝ)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => scalarDiscountOccupation
      (fun t => X t ω) (scalarInteriorHorizon n) rate f) atTop
      (𝓝 (scalarDiscountOccupation (fun t => X t ω) ⊤ rate f)) := by
    filter_upwards [hX, hJ] with ω hc hb
    apply scalarDiscountOccupation_tendsto (fun t => X t ω) hc rate hRate f
      (hf.comp_continuous hc hb) D (fun t => hD _ (hb t))
    intro s
    obtain ⟨n, hn⟩ := scalarInteriorHorizon_covers s
    exact eventually_atTop.mpr ⟨n, fun m hm => iff_of_true
      (hn.le.trans (scalarInteriorHorizon_monotone hm)) le_top⟩
  have hbd : ∀ᵐ ω ∂P, ∀ τ : WithTop ℝ≥0,
      ‖scalarDiscountOccupation (fun t => X t ω) τ rate f‖ ≤ M := by
    filter_upwards [hX, hJ] with ω hc hb τ
    exact (scalarDiscountOccupation_integrable_bound
      (fun t => X t ω) hc rate hRate f (hf.comp_continuous hc hb) D (fun t => hD _ (hb t)) τ).2
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hcap n).aestronglyMeasurable) hlim
  refine ⟨(integrable_const M).mono' hm (hbd.mono fun _ h => h ⊤), ?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (hcap n).aestronglyMeasurable) (integrable_const M)
    (fun n => hbd.mono fun _ h => h (scalarInteriorHorizon n)) hlim

namespace ScalarCompactHorizonFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

/-- The conservative stopped path occupies a hit spatial endpoint for all
remaining time. It is continuous and is not killed there. -/
theorem path_freezes_at_exit {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, F.exitTime ω = (s : WithTop ℝ≥0) →
      ∀ t ≥ s, F.path t ω = F.path s ω := by
  filter_upwards [F.finite_exit_eventually_clock R hlx hxu hI,
    F.path_prefix R hlx hxu hI] with ω he hp s hs t hst
  obtain ⟨n, hn⟩ := scalarInteriorHorizon_covers t
  obtain ⟨m, hm⟩ := eventually_atTop.mp (he s hs)
  let k := max n m
  have ht : t ≤ scalarInteriorHorizon k :=
    hn.le.trans (scalarInteriorHorizon_monotone (le_max_left _ _))
  rw [← hp k t ht, ← hp k s (hst.trans ht)]
  simp only [stoppedPath, hm k (le_max_right _ _), min_eq_right hst, min_self]

/-- Full discounted occupation of the actual absorbed path, with its
conservative endpoint continuation. -/
def absorbedDiscountOccupation (rate : ℝ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  scalarDiscountOccupation (fun t => F.path t ω) ⊤ rate f

private theorem full_cap_occupation_split {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I)
    {rate : ℝ} (v f : ℝ → ℝ) (hf : ContinuousOn f (Icc l u))
    (hvl : f l = rate * v l) (hvu : f u = rate * v u) :
    ∀ᵐ ω ∂P, ∀ n,
      scalarDiscountOccupation (fun t => F.path t ω) (scalarInteriorHorizon n) rate f =
        F.cappedDiscountOccupation n rate f ω +
          Real.exp (-rate * (F.clock n ω : ℝ)) * v ((F.prefix_data n).path (F.clock n ω) ω) -
          Real.exp (-rate * (scalarInteriorHorizon n : ℝ)) * v (F.path (scalarInteriorHorizon n) ω) := by
  filter_upwards [F.path_prefix R hlx hxu hI, F.path_original_prefix R hlx hxu hI,
    F.path_continuous R hlx hxu hI, F.path_mem_compact R hlx hxu hI] with ω hp hpre hcont hbound n
  let s := F.clock n ω
  let T := scalarInteriorHorizon n
  let y := (F.prefix_data n).path s ω
  let g (r : ℝ) := Real.exp (-rate * r) * f (F.path r.toNNReal ω)
  have hs : s ≤ T := boundedClosedExitTime_le (scalarInteriorSensor (F.prefix_data n).path l u) _ ω
  have hst (t : ℝ≥0) (hts : s ≤ t) (htT : t ≤ T) : F.path t ω = y := by
    rw [← hp n t htT]
    exact congrArg (fun q => (F.prefix_data n).path q ω) (min_eq_right hts)
  have hgc : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((hf.comp_continuous hcont hbound).comp continuous_real_toNNReal)
  have hLeft : (∫ r in (0 : ℝ)..(s : ℝ), g r) = F.cappedDiscountOccupation n rate f ω := by
    rw [intervalIntegral.integral_of_le s.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    change Real.exp (-rate * r) * f (F.path r.toNNReal ω) =
      Real.exp (-rate * r) * f ((F.prefix_data n).path r.toNNReal ω)
    rw [hpre n r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
  have hTail : (∫ r in (s : ℝ)..(T : ℝ), g r) =
      Real.exp (-rate * (s : ℝ)) * v y - Real.exp (-rate * (T : ℝ)) * v y := by
    rcases eq_or_lt_of_le hs with he | hlt
    · rw [he, intervalIntegral.integral_same, sub_self]
    · have hEnd := (F.prefix_data n).exit_endpoint_of_lt_cap (scalarInteriorHorizon_pos n) hlx hxu ω hlt
      have hyv : f y = rate * v y := by
        rcases hEnd with he | he
        · change y = l at he
          rw [he, hvl]
        · change y = u at he
          rw [he, hvu]
      have hG (r : ℝ) (hr : r ∈ uIcc (s : ℝ) T) :
          g r = Real.exp (-rate * r) * (rate * v y) := by
        rw [uIcc_of_le (NNReal.coe_le_coe.mpr hs)] at hr
        change Real.exp (-rate * r) * f (F.path r.toNNReal ω) = _
        rw [hst r.toNNReal ((Real.le_toNNReal_iff_coe_le (s.coe_nonneg.trans hr.1)).mpr hr.1)
          (Real.toNNReal_le_iff_le_coe.mpr hr.2), hyv]
      rw [intervalIntegral.integral_congr hG]
      have hDer (r : ℝ) : HasDerivAt (fun z => -(Real.exp (-rate * z)) * v y)
          (Real.exp (-rate * r) * (rate * v y)) r := by
        convert (((hasDerivAt_id r).const_mul (-rate)).exp.neg.mul_const (v y)) using 1
        · funext z
          simp only [Pi.neg_apply, id_eq]
        · simp only [id_eq]
          ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hDer r)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul_const
          (rate * v y)).intervalIntegrable _ _)]
      ring
  rw [scalarDiscountOccupation_finite, ← intervalIntegral.integral_of_le T.coe_nonneg,
    ← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable 0 s)
      (hgc.intervalIntegrable s T), hLeft, hTail, hst T hs le_rfl]
  ring

/-- For the actual conservative absorbed compact process the endpoint
discount is preserved. A Poisson test with the absorbing trace values
represents the full resolvent, including paths that already exited. -/
theorem absorbedDiscountOccupation_eq_poisson
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {A C rate : ℝ} (hAl : A < l) (hlx : l < x) (hxu : x < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) (hRate : 0 < rate)
    (v f : ℝ → ℝ) (hv : ContDiffOn ℝ 2 v (Ioo A C)) (hf : ContinuousOn f (Icc l u))
    (hODE : ∀ z ∈ Icc l u, rate * v z - scalarDiffusionGenerator a b v z = f z)
    (hvl : f l = rate * v l) (hvu : f u = rate * v u) :
    Integrable (F.absorbedDiscountOccupation rate f) P ∧
      (∫ ω, F.absorbedDiscountOccupation rate f ω ∂P) = v x := by
  let T := scalarInteriorHorizon
  let cap (n : ℕ) (ω : Ω) := Real.exp (-rate * (T n : ℝ)) * v (F.path (T n) ω)
  let term (n : ℕ) (ω : Ω) :=
    Real.exp (-rate * (F.clock n ω : ℝ)) * v ((F.prefix_data n).path (F.clock n ω) ω)
  let occ (n : ℕ) (ω : Ω) :=
    scalarDiscountOccupation (fun t => F.path t ω) (T n) rate f
  have hI : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  have hJ : Icc l u ⊆ Ioo A C := fun _ hz => ⟨hAl.trans_le hz.1, hz.2.trans_lt huC⟩
  have hvC := hv.continuousOn.mono hJ
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hf
  obtain ⟨V, hV⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn hvC
  have hCapM (n : ℕ) : AEStronglyMeasurable (cap n) P := by
    have hmeas : Measurable ((Icc l u).indicator v) := by
      have hvM : Measurable (fun z : Icc l u => v z.val) :=
        (continuousOn_iff_continuous_domRestrict.mp hvC).measurable
      have h := hvM.dite (g := fun _ : ((Icc l u)ᶜ : Set ℝ) => (0 : ℝ))
        measurable_const measurableSet_Icc
      convert h using 1
      funext z
      by_cases hz : z ∈ Icc l u
      · rw [indicator_of_mem hz, dite_eq_left hz]
      · rw [indicator_of_notMem hz, dite_eq_right hz]
    have hX := ((F.path_adapted (T n)).mono (ℱ.le (T n))).measurable
    refine ((hmeas.comp hX).const_mul (Real.exp (-rate * (T n : ℝ)))).aestronglyMeasurable.congr ?_
    filter_upwards [F.path_mem_compact R hlx hxu hI] with ω hb
    change Real.exp (-rate * (T n : ℝ)) * (Icc l u).indicator v (F.path (T n) ω) = _
    rw [indicator_of_mem (hb (T n))]
  have hCapB (n : ℕ) : ∀ᵐ ω ∂P, ‖cap n ω‖ ≤ Real.exp (-rate * (T n : ℝ)) * V := by
    filter_upwards [F.path_mem_compact R hlx hxu hI] with ω hb
    change ‖Real.exp (-rate * (T n : ℝ)) * v (F.path (T n) ω)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hV _ (hb (T n))) (Real.exp_nonneg _)
  have hCapI (n : ℕ) : Integrable (cap n) P :=
    (integrable_const _).mono' (hCapM n) (hCapB n)
  have hPoisson (n : ℕ) := (F.prefix_data n).exit_discount_poisson (F.noise_cap n) (F.noise_bound n)
    (scalarInteriorHorizon_pos n) hlx hxu (fun z hz => (R.positive z (hI hz)).le)
    rate isOpen_Ioo v f hv hJ hODE
  have hSplit := F.full_cap_occupation_split R hlx hxu hI v f hf hvl hvu (rate := rate)
  have hOccI (n : ℕ) : Integrable (occ n) P :=
    (((hPoisson n).2.1.add (hPoisson n).1).sub (hCapI n)).congr
      (hSplit.mono fun _ hw => (hw n).symm)
  have hOcc (n : ℕ) : (∫ ω, occ n ω ∂P) = v x - ∫ ω, cap n ω ∂P := by
    rw [integral_congr_ae (hSplit.mono fun _ hw => hw n)]
    change (∫ ω, F.cappedDiscountOccupation n rate f ω + term n ω - cap n ω ∂P) = _
    have hCi : Integrable (F.cappedDiscountOccupation n rate f) P := (hPoisson n).2.1
    have hTi : Integrable (term n) P := (hPoisson n).1
    have hsub := integral_sub (hCi.add hTi) (hCapI n)
    have hadd := integral_add hCi hTi
    simp only [Pi.add_apply] at hsub hadd
    have hEq : (∫ ω, F.cappedDiscountOccupation n rate f ω ∂P) =
        v x - ∫ ω, term n ω ∂P := (hPoisson n).2.2
    rw [hsub, hadd, hEq]
    ring
  let D₀ : ℝ≥0 := ⟨max D 0, le_max_right _ _⟩
  have hlim := scalarDiscountOccupation_top_integrable_tendsto F.path
    (F.path_continuous R hlx hxu hI) (F.path_mem_compact R hlx hxu hI) hRate f hf D₀
    (fun z hz => (hD z hz).trans (le_max_left _ _)) hOccI
  have hZero : Tendsto (fun n => ∫ ω, cap n ω ∂P) atTop (𝓝 0) := by
    apply squeeze_zero_norm
      (fun n => by simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (hCapB n))
    exact scalarInteriorHorizon_discount_tendsto rate hRate V
  have hVal : Tendsto (fun n => ∫ ω, occ n ω ∂P) atTop (𝓝 (v x)) := by
    simp_rw [hOcc]
    simpa only [sub_zero] using
      (show Tendsto (fun _ : ℕ => v x) atTop (𝓝 (v x)) from tendsto_const_nhds).sub hZero
  exact ⟨hlim.1, tendsto_nhds_unique hlim.2 hVal⟩

end ScalarCompactHorizonFamily
end InterlacingDiffusions.Stochastic
