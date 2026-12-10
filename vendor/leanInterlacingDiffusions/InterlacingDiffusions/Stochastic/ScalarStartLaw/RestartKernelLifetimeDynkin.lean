module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeDynkinData
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeAtomless

/-! Dynkin evolution of actual interior-lifetime scalar laws, tested by a
C² function with topological support compactly contained in the interval. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ}

namespace ScalarInteriorFamily

variable {x : ℝ} {E : ScalarInteriorExhaustion I x}
    (X : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

private theorem integral_killedLaw_eq_cutoff (g : ℝ → ℝ) (hg : Measurable g) (s : ℝ≥0) :
    (∫ y, g y ∂X.killedLaw s) = ∫ ω, scalarLifetimeCutoff X.lifetime X.path g s ω ∂P := by
  have hs : MeasurableSet {ω | (s : WithTop ℝ≥0) < X.lifetime ω} :=
    ℱ.le s _ (X.survival_measurableSet s)
  have hX := ((X.path_adapted s).mono (ℱ.le s)).measurable
  rw [killedLaw, integral_map hX.aemeasurable hg.aestronglyMeasurable, ← integral_indicator hs]
  simp only [scalarLifetimeCutoff, indicator_apply, mem_ofPred_eq]

private theorem cutoff_bound {g : ℝ → ℝ} {C : ℝ≥0} (hC : ∀ y, ‖g y‖ ≤ (C : ℝ))
    (τ : Ω → WithTop ℝ≥0) (s : ℝ≥0) (ω : Ω) : ‖scalarLifetimeCutoff τ X.path g s ω‖ ≤ (C : ℝ) := by
  unfold scalarLifetimeCutoff
  split_ifs
  · exact hC _
  · simpa only [norm_zero] using C.coe_nonneg

private theorem integral_stage_cutoff_tendsto (g : ℝ → ℝ) (hg : Measurable g)
    (C : ℝ≥0) (hC : ∀ y, ‖g y‖ ≤ (C : ℝ)) (s : ℝ≥0) :
    Tendsto (fun n => ∫ ω, scalarLifetimeCutoff (fun ω => (X.clock n ω : WithTop ℝ≥0)) X.path g s ω ∂P)
      atTop (𝓝 (∫ ω, scalarLifetimeCutoff X.lifetime X.path g s ω ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ))
  · intro n
    apply Measurable.aestronglyMeasurable
    unfold scalarLifetimeCutoff
    exact Measurable.ite (measurableSet_lt measurable_const (X.clock_isStoppingTime n).measurable')
      (hg.comp ((X.path_adapted s).mono (ℱ.le s)).measurable) measurable_const
  · exact integrable_const _
  · exact fun n => ae_of_all _ (X.cutoff_bound hC _ s)
  · filter_upwards [X.consistency_event] with ω hConsistent
    apply tendsto_const_nhds.congr'
    by_cases hs : (s : WithTop ℝ≥0) < X.lifetime ω
    · obtain ⟨N,hN⟩ := (X.clock_lt_lifetime_coverage ω s).mp hs
      filter_upwards [eventually_ge_atTop N] with n hn
      have hns := hN.trans_le (hConsistent N n hn).1
      simp only [scalarLifetimeCutoff, hs, WithTop.coe_lt_coe, hns, ite_true]
    · apply Eventually.of_forall
      intro n
      have hns : ¬ s < X.clock n ω := fun h => hs ((X.clock_lt_lifetime_coverage ω s).mpr ⟨n,h⟩)
      simp only [scalarLifetimeCutoff, hs, WithTop.coe_lt_coe, hns, ite_false]

/-- Actual killed Dynkin evolution up to arbitrary finite time, with terminal
values at physical exits eliminated by the genuine interior compact support. -/
theorem killedLaw_dynkin (R : ScalarDiffusionRegularOn a b I)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I)
    (t : ℝ≥0) :
    (∫ y, f y ∂X.killedLaw t) - f x =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ y, scalarDiffusionGenerator a b f y ∂X.killedLaw r.toNNReal := by
  let g := scalarDiffusionGenerator a b f
  obtain ⟨hg,hGK,_⟩ := ScalarStartLaw.scalarGenerator_continuous_compactSupport R hf hK hKI
  obtain ⟨C_f,hfB⟩ := ScalarStartLaw.exists_nnreal_bound_of_compactSupport hf.continuous hK
  obtain ⟨C_g,hgB⟩ := ScalarStartLaw.exists_nnreal_bound_of_compactSupport hg hGK
  let τ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := X.clock n ω
  let T (n : ℕ) := ∫ ω, scalarLifetimeCutoff (τ n) X.path f t ω ∂P
  let V (n : ℕ) := ∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ ω,
    scalarLifetimeCutoff (τ n) X.path g r.toNNReal ω ∂P
  have hτ (n : ℕ) : Measurable (τ n) := (X.clock_isStoppingTime n).measurable'
  obtain ⟨N,hN⟩ := E.eventually_contains_compact hK hKI
  obtain ⟨M,hM⟩ := scalarInteriorHorizon_covers t
  have hPass : ∀ᶠ n : ℕ in atTop, T n - f x = V n := by
    filter_upwards [eventually_ge_atTop (max N M)] with n hn
    have hKn := hN n ((le_max_left N M).trans hn)
    have hTn := hM.trans_le (scalarInteriorHorizon_monotone ((le_max_right N M).trans hn))
    let S := X.prefix_data n
    have hTouch (ω : Ω) (hclock : X.clock n ω ≤ t) :
        S.path (X.clock n ω) ω = E.lower n ∨ S.path (X.clock n ω) ω = E.upper n := by
      have h := boundedClosedExitTime_touch (scalarInteriorSensor S.path (E.lower n) (E.upper n))
        (scalarInteriorHorizon n) ω (scalarInteriorSensor_continuous _ _ _ ω (S.continuous_path ω))
        (show X.clock n ω < scalarInteriorHorizon n from hclock.trans_lt hTn)
      have hb := S.prefix_bounds (scalarInteriorHorizon_pos n) (E.lower_initial n) (E.upper_initial n)
        ω (t := X.clock n ω) le_rfl
      change min (S.path (X.clock n ω) ω-E.lower n) (E.upper n-S.path (X.clock n ω) ω) ≤ 0 at h
      rcases min_le_iff.mp h with hl | hu
      · exact Or.inl (le_antisymm (by linarith) hb.1)
      · exact Or.inr (le_antisymm hb.2 (by linarith))
    have hTerminal : T n = ∫ ω, f (S.path (min t (X.clock n ω)) ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [X.path_prefix] with ω hω
      by_cases hs : t < X.clock n ω
      · simp only [scalarLifetimeCutoff,τ,WithTop.coe_lt_coe,hs,ite_true,min_eq_left hs.le]
        exact congrArg f (hω n t hs.le)
      · have hclock := le_of_not_gt hs
        simp only [scalarLifetimeCutoff,τ,WithTop.coe_lt_coe,hs,ite_false,min_eq_right hclock]
        symm
        apply image_eq_zero_of_notMem_tsupport
        intro h
        have hi := hKn h
        rcases hTouch ω hclock with hlow | hupp
        · exact (lt_irrefl _) (hlow ▸ hi.1)
        · exact (lt_irrefl _) (hupp ▸ hi.2)
    have hOcc : V n = ∫ ω, (∫ r in Ioc (0 : ℝ) ((min t (X.clock n ω) : ℝ≥0) : ℝ),
        g (S.path r.toNNReal ω)) ∂P := by
      change (∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ ω, scalarLifetimeCutoff (τ n) X.path g r.toNNReal ω ∂P) = _
      rw [← ScalarStartLaw.integral_bounded_occupation_swap X.path_joint_measurable (hτ n) hg.measurable C_g hgB t]
      apply integral_congr_ae
      filter_upwards [X.path_prefix] with ω hω
      simp only [scalarLifetimeCutoff,τ,WithTop.coe_lt_coe]
      refine (ScalarStartLaw.integral_strict_occupation_eq_stopped (fun v => X.path v ω) g t (X.clock n ω)).trans ?_
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hrc : r.toNNReal ≤ X.clock n ω :=
        (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _)
      exact congrArg g (hω n r.toNNReal hrc)
    rw [hTerminal,hOcc]
    exact (S.prefix_dynkin_local (X.noise_cap n) (X.noise_bound n) (scalarInteriorHorizon_pos n)
      (E.lower_initial n) (E.upper_initial n) (fun y hy => (R.positive y (E.inside n hy)).le)
      R.isOpen f hf.contDiffOn (E.inside n) t hTn.le).2.2
  have htendT : Tendsto (fun n => T n - f x) atTop (𝓝 ((∫ y, f y ∂X.killedLaw t) - f x)) := by
    rw [X.integral_killedLaw_eq_cutoff f hf.continuous.measurable t]
    exact (X.integral_stage_cutoff_tendsto f hf.continuous.measurable C_f hfB t).sub_const _
  have htendV : Tendsto V atTop (𝓝 (∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ y, g y ∂X.killedLaw r.toNNReal)) := by
    simp_rw [X.integral_killedLaw_eq_cutoff g hg.measurable]
    let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
    let : IsFiniteMeasure μ := ⟨by dsimp only [μ]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    apply tendsto_integral_of_dominated_convergence (fun _ => (C_g : ℝ))
    · intro n
      have hm := ScalarStartLaw.measurable_occupation_integrand X.path_joint_measurable (hτ n) hg.measurable
      exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply ae_of_all _
      intro r
      change ‖∫ ω, scalarLifetimeCutoff (τ n) X.path g r.toNNReal ω ∂P‖ ≤ (C_g : ℝ)
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ (X.cutoff_bound hgB _ r.toNNReal))).trans
        (by rw [probReal_univ,mul_one])
    · exact ae_of_all _ (fun r => X.integral_stage_cutoff_tendsto g hg.measurable C_g hgB r.toNNReal)
  exact tendsto_nhds_unique (htendT.congr' hPass) htendV

end ScalarInteriorFamily

namespace ScalarStartLaw.LifetimeScalarKernelFamily

variable {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- The jointly measurable actual lifetime transition satisfies Dynkin
for compactly supported interior C² tests under the source (R). -/
theorem integral_kernel_dynkin (x : I) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hK : HasCompactSupport f) (hKI : tsupport f ⊆ I) (t : ℝ≥0) :
    (∫ y, f y ∂F.kernel R (x,t)) - f x.val =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ y, scalarDiffusionGenerator a b f y ∂F.kernel R (x,r.toNNReal) :=
  (F.interior x).killedLaw_dynkin R f hf hK hKI t

end ScalarStartLaw.LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic
