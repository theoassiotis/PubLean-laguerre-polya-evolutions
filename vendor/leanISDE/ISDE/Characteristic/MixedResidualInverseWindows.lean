import ISDE.Characteristic.ResidualDiffusionStops
import ISDE.Probability.StoppedReciprocalDriverPaths

/-! Reciprocal-integrand windows for a strict mixed enhanced path law.
A window that is already closed at zero carries zero stochastic residual
and covariance, while its clipped coefficient stays strictly positive. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal
open MatrixBougerol.RelativeNullAugmentation

/-- The common positive coefficient floor tends to zero. -/
noncomputable def mixedResidualInverseFloor (m : ℕ) : Time := 1 / ((m : Time) + 1)

@[simp] theorem coe_mixedResidualInverseFloor (m : ℕ) :
    (mixedResidualInverseFloor m : ℝ) = 1 / ((m : ℝ) + 1) := by
  simp [mixedResidualInverseFloor]

theorem mixedResidualInverseFloor_pos (m : ℕ) : 0 < mixedResidualInverseFloor m :=
  div_pos zero_lt_one (by positivity)

private theorem mixedResidualInverseFloor_le_one (m : ℕ) : mixedResidualInverseFloor m ≤ 1 := by
  rw [mixedResidualInverseFloor, div_le_one (by positivity)]
  exact le_add_of_nonneg_left bot_le

private theorem antitone_coe_mixedResidualInverseFloor :
    Antitone (fun m => (mixedResidualInverseFloor m : ℝ)) := by
  intro m n hmn
  simp only [coe_mixedResidualInverseFloor]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (add_le_add_left (by exact_mod_cast hmn) 1)

private noncomputable def mixedResidualInverseLowerClock (k m : ℕ) (p : Path OmegaPlus) : Time :=
  cappedDownwardHitTime (m : Time) (mixedResidualInverseFloor m) (particleCoordinatePath k p)

private theorem mixedResidualInverseLowerClock_raw (k m : ℕ) (p : Path OmegaPlus) :
    mixedResidualInverseLowerClock k m p = boundedClosedExitTime
      (fun t q => particleCoordinatePath k q t - (mixedResidualInverseFloor m : ℝ)) (m : Time) p :=
  (boundedClosedExitTime_eq_cappedDownwardHitTime (particleCoordinatePath k) _ _ p).symm

private theorem isStoppingTime_mixedResidualInverseLowerClock
    (μ : Measure (Path OmegaPlus)) (k m : ℕ) :
    IsStoppingTime (augmentedPathFiltration μ)
      (fun p => (mixedResidualInverseLowerClock k m p : WithTop Time)) :=
  isStoppingTime_cappedDownwardHitTime (augmentedPathFiltration μ) (particleCoordinatePath k)
    (stronglyAdapted_particleCoordinate_augmented μ k) _ _

private theorem monotone_mixedResidualInverseLowerClock (k : ℕ) (p : Path OmegaPlus) :
    Monotone (fun m => mixedResidualInverseLowerClock k m p) := by
  intro m n hmn
  unfold mixedResidualInverseLowerClock
  apply ((antitone_cappedDownwardHitTime (m : Time) (particleCoordinatePath k p))
    (antitone_coe_mixedResidualInverseFloor hmn)).trans
  change cappedDownwardHitTime (m : Time) (mixedResidualInverseFloor n)
    (particleCoordinatePath k p) ≤ cappedDownwardHitTime (n : Time) (mixedResidualInverseFloor n)
      (particleCoordinatePath k p)
  rw [cappedDownwardHitTime_prefix _ _ (Nat.cast_le.mpr hmn)]
  exact min_le_right _ _

private theorem tendsto_mixedResidualInverseLowerClock (k : ℕ) (p : Path OmegaPlus)
    (hp : ∀ t, IsStrict (particles (p t))) :
    Tendsto (fun m => mixedResidualInverseLowerClock k m p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro L
  let X := particleCoordinatePath k p
  obtain ⟨u, _, huMin⟩ := (isCompact_Icc : IsCompact (Icc (0 : Time) L)).exists_isMinOn
    ⟨0, le_rfl, bot_le⟩ X.continuous.continuousOn
  have hpos : 0 < X u := (hp u).2 k
  have hFloor : Tendsto (fun m => (mixedResidualInverseFloor m : ℝ)) atTop (𝓝 0) := by
    simpa only [coe_mixedResidualInverseFloor] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [hFloor.eventually (Iio_mem_nhds hpos),
    (tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := Time)) (L+1))] with m hm hCap
  have hlt : L < (m : Time) := (lt_add_one L).trans_le hCap
  by_contra! hn
  obtain ⟨s, hs, hHit⟩ := (cappedDownwardHitTime_le_iff (m : Time)
    (mixedResidualInverseFloor m) X hlt).mp hn.le
  exact (not_lt_of_ge ((huMin ⟨bot_le, hs⟩).trans hHit)) hm

variable {η : ℝ} {μ : Measure (Path OmegaPlus)} {k : ℕ} {J : ℕ → Path OmegaPlus → Path ℝ}

/-- The common mixed-law reconstruction clock stops at the earlier of the
residual-amplitude exit and the lower exit for the last coordinate. -/
noncomputable def mixedResidualInverseClock
    (L : AugmentedResidualClocks η (k+1) μ J) (m : ℕ) (p : Path OmegaPlus) : Time :=
  min (L.σ m p) (mixedResidualInverseLowerClock k m p)

theorem isStoppingTime_mixedResidualInverseClock (L : AugmentedResidualClocks η (k+1) μ J) (m : ℕ) :
    IsStoppingTime (augmentedPathFiltration μ)
      (fun p => (mixedResidualInverseClock L m p : WithTop Time)) := by
  simpa only [mixedResidualInverseClock, WithTop.coe_min] using
    (L.isStoppingTime m).min (isStoppingTime_mixedResidualInverseLowerClock μ k m)

theorem mixedResidualInverseClock_le_cap (L : AugmentedResidualClocks η (k+1) μ J)
    (m : ℕ) (p : Path OmegaPlus) : mixedResidualInverseClock L m p ≤ (m : Time) :=
  (min_le_left _ _).trans (L.clock_le_cap m p)

theorem monotone_mixedResidualInverseClock (L : AugmentedResidualClocks η (k+1) μ J)
    (p : Path OmegaPlus) : Monotone (fun m => mixedResidualInverseClock L m p) :=
  (L.clock_monotone p).min (monotone_mixedResidualInverseLowerClock k p)

theorem tendsto_mixedResidualInverseClock (L : AugmentedResidualClocks η (k+1) μ J)
    (p : Path OmegaPlus) (hp : ∀ t, IsStrict (particles (p t))) :
    Tendsto (fun m => mixedResidualInverseClock L m p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro t
  filter_upwards [tendsto_atTop.mp (L.clock_tendsto p) t,
    tendsto_atTop.mp (tendsto_mixedResidualInverseLowerClock k p hp) t] with m hm hn
  exact le_min hm hn

/-- A strictly positive deterministic upper bound accommodates windows that
close immediately, independently of the sign of the raw trace level. -/
noncomputable def mixedResidualInverseUpper
    (L : AugmentedResidualClocks η (k+1) μ J) (m : ℕ) : Time := max 1 (L.R m).toNNReal

private theorem mixedResidualInverseFloor_le_upper
    (L : AugmentedResidualClocks η (k+1) μ J) (m : ℕ) :
    mixedResidualInverseFloor m ≤ mixedResidualInverseUpper L m :=
  (mixedResidualInverseFloor_le_one m).trans (le_max_left _ _)

private theorem level_le_mixedResidualInverseUpper
    (L : AugmentedResidualClocks η (k+1) μ J) (m : ℕ) :
    L.R m ≤ (mixedResidualInverseUpper L m : ℝ) :=
  (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))

/-- The exact stopped residual chosen in the common augmented filtration. -/
noncomputable def mixedResidualInverseIntegrator (L : AugmentedResidualClocks η (k+1) μ J)
    (m : ℕ) (i : Fin (k+1)) (t : Time) (p : Path OmegaPlus) : ℝ :=
  J i.val p (min t (mixedResidualInverseClock L m p))

/-- Stopped particle coordinate clipped between the two deterministic
bounds. Clipping has no effect on any positive-length stopped interval. -/
noncomputable def mixedResidualInverseDiffusion (L : AugmentedResidualClocks η (k+1) μ J)
    (m : ℕ) (i : Fin (k+1)) (t : Time) (p : Path OmegaPlus) : ℝ :=
  max (mixedResidualInverseFloor m : ℝ) (min (mixedResidualInverseUpper L m : ℝ)
    (particleCoordinatePath i.val p (min t (mixedResidualInverseClock L m p))))

private theorem ae_mixedResidualAmplitudeClock_bounds (L : AugmentedResidualClocks η (k+1) μ J)
    (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t))) :
    ∀ᵐ p ∂μ, ∀ m, 0 < L.σ m p → ∀ r ≤ L.σ m p,
      (∀ i < k+1, ‖J i p r‖ ≤ L.R m) ∧ (gamma (p r) : ℝ) ≤ L.R m := by
  filter_upwards [L.ae_clock_agreement, hStrict] with p hp hs m hm t ht
  obtain ⟨hJ, _, hClock⟩ := hp
  have hStart := boundedClosedExitTime_before
    (residualTraceSensor (k+1) (enhancedParticleResidual η) (L.R m)) (m : Time) p 0 (hClock m ▸ hm)
  have hR : (gamma (p 0) : ℝ) ≤ L.R m :=
    (le_max_right _ _).trans (sub_pos.mp hStart).le
  rw [hClock] at ht
  have hb := residualTraceSize_bounds (k+1) (enhancedParticleResidual η) p
    (fun i _ => continuous_enhancedParticleResidual_along_strict η i p hs)
    (fun i _ => enhancedParticleResidual_zero η i p) hR _ t ht
  exact ⟨fun i hi => hJ i t ▸ hb.1 i hi, hb.2⟩

private theorem floor_le_particle_before_mixedResidualInverseLowerClock
    (k m : ℕ) (p : Path OmegaPlus) (hPos : 0 < mixedResidualInverseLowerClock k m p)
    (i : Fin (k+1)) (t : Time) (ht : t ≤ mixedResidualInverseLowerClock k m p) :
    (mixedResidualInverseFloor m : ℝ) ≤ particleCoordinatePath i.val p t := by
  rw [mixedResidualInverseLowerClock_raw] at hPos ht
  have hStart := boundedClosedExitTime_before
    (fun t p => particleCoordinatePath k p t - (mixedResidualInverseFloor m : ℝ))
    (m : Time) p 0 hPos
  have h := boundedClosedExitTime_nonneg_through
    (fun t p => particleCoordinatePath k p t - (mixedResidualInverseFloor m : ℝ)) (m : Time)
    p ((particleCoordinatePath k p).continuous.sub continuous_const) hStart.le t ht
  exact (sub_nonneg.mp h).trans ((particles (p t)).property.1 (Nat.le_of_lt_succ i.isLt))

/-- One event gives the literal coefficient of every labelled residual at
every time of each positive-length localization. -/
theorem ae_mixedResidualInverseDiffusion_eq_on_prefix (L : AugmentedResidualClocks η (k+1) μ J)
    (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t))) :
    ∀ᵐ p ∂μ, ∀ m i t, 0 < mixedResidualInverseClock L m p → t ≤ mixedResidualInverseClock L m p →
      mixedResidualInverseDiffusion L m i t p = particleCoordinatePath i.val p t := by
  filter_upwards [ae_mixedResidualAmplitudeClock_bounds L hStrict] with p hp m i t hPos ht
  have hA := min_le_left (L.σ m p) (mixedResidualInverseLowerClock k m p)
  have hB := min_le_right (L.σ m p) (mixedResidualInverseLowerClock k m p)
  have hLow := floor_le_particle_before_mixedResidualInverseLowerClock k m p
    (hPos.trans_le hB) i t (ht.trans hB)
  have hUp : particleCoordinatePath i.val p t ≤ (mixedResidualInverseUpper L m : ℝ) := by
    exact (le_abs_self (particleCoordinatePath i.val p t)).trans
      ((norm_particle_le_trace (p t) i.val).trans
        ((hp m (hPos.trans_le hA) t (ht.trans hA)).2.trans (level_le_mixedResidualInverseUpper L m)))
  simp only [mixedResidualInverseDiffusion, min_eq_left ht, min_eq_right hUp, max_eq_right hLow]


private theorem martingale_stop_mixedResidualInverseClock
    [IsProbabilityMeasure μ] (L : AugmentedResidualClocks η (k+1) μ J) (m : ℕ)
    (M : Time → Path OmegaPlus → ℝ)
    (hM : Martingale (stoppedProcess M (fun p => (L.σ m p : WithTop Time)))
      (augmentedPathFiltration μ) μ)
    (hMc : ∀ p, Continuous (fun t => M t p))
    (C : ℝ) (hC : ∀ᵐ p ∂μ, ∀ t, ‖M (min t (L.σ m p)) p‖ ≤ C) :
    Martingale (stoppedProcess M (fun p => (mixedResidualInverseClock L m p : WithTop Time)))
      (augmentedPathFiltration μ) μ := by
  let ℱ := augmentedPathFiltration μ
  let q (t : Time) (p : Path OmegaPlus) := particleCoordinatePath k p t - (mixedResidualInverseFloor m : ℝ)
  let M₀ := stoppedProcess M (fun p => (L.σ m p : WithTop Time))
  have hqa : StronglyAdapted ℱ q := fun t =>
    (stronglyAdapted_particleCoordinate_augmented μ k t).sub stronglyMeasurable_const
  have hqc : ∀ᵐ p ∂μ, Continuous (fun t => q t p) :=
    Eventually.of_forall fun p => (particleCoordinatePath k p).continuous.sub continuous_const
  have hc (p : Path OmegaPlus) : Continuous (fun t => M₀ t p) := by
    simp only [M₀, stoppedProcess_coeTime_apply]
    exact (hMc p).comp (continuous_id.min continuous_const)
  have hb : ∀ᵐ p ∂μ, ∀ t, ‖M₀ t p‖ ≤ C := by
    simpa only [M₀, stoppedProcess_coeTime_apply] using hC
  have h := Finite.martingale_closedExitStopped ℱ q hqa hqc (m : Time) M₀ hM
    (Eventually.of_forall hc) C hb
  have hStopped : Martingale (stoppedProcess M₀ (fun p => (mixedResidualInverseLowerClock k m p : WithTop Time)))
      ℱ μ := by
    apply h.congr (hM.stronglyAdapted.stoppedProcess hc (isStoppingTime_mixedResidualInverseLowerClock μ k m))
    intro t
    filter_upwards [Finite.ae_closedExitStopped_eq q (m : Time) hqc M₀ (Eventually.of_forall hc)] with p hp
    rw [hp t, stoppedProcess_coeTime_apply, mixedResidualInverseLowerClock_raw]
  have he : stoppedProcess M₀ (fun p => (mixedResidualInverseLowerClock k m p : WithTop Time)) =
      stoppedProcess M (fun p => (mixedResidualInverseClock L m p : WithTop Time)) := by
    funext t p
    simp only [M₀, stoppedProcess_coeTime_apply, mixedResidualInverseClock,
      min_assoc, min_comm (mixedResidualInverseLowerClock k m p) (L.σ m p)]
  exact he ▸ hStopped

private theorem stronglyAdapted_mixedResidualInverseDiffusion
    (L : AugmentedResidualClocks η (k+1) μ J) (m : ℕ) (i : Fin (k+1)) :
    StronglyAdapted (augmentedPathFiltration μ) (mixedResidualInverseDiffusion L m i) := by
  have hX := (stronglyAdapted_particleCoordinate_augmented μ i.val).stoppedProcess
    (fun p => (particleCoordinatePath i.val p).continuous) (isStoppingTime_mixedResidualInverseClock L m)
  have hClip : Continuous (fun x : ℝ => max (mixedResidualInverseFloor m : ℝ)
      (min (mixedResidualInverseUpper L m : ℝ) x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  intro t
  have h := hClip.comp_stronglyMeasurable (hX t)
  change StronglyMeasurable[(augmentedPathFiltration μ) t] (fun p =>
    max (mixedResidualInverseFloor m : ℝ) (min (mixedResidualInverseUpper L m : ℝ)
      (particleCoordinatePath i.val p (min t (mixedResidualInverseClock L m p)))))
  simpa only [Function.comp_def, stoppedProcess_coeTime_apply] using h

private theorem continuous_mixedResidualInverseDiffusion
    (L : AugmentedResidualClocks η (k+1) μ J) (m : ℕ) (i : Fin (k+1)) (p : Path OmegaPlus) :
    Continuous (fun t => mixedResidualInverseDiffusion L m i t p) :=
  continuous_const.max (continuous_const.min
    ((particleCoordinatePath i.val p).continuous.comp (continuous_id.min continuous_const)))

private theorem mixedResidualInverseDiffusion_bounds
    (L : AugmentedResidualClocks η (k+1) μ J) (m : ℕ) (i : Fin (k+1)) (t : Time) (p : Path OmegaPlus) :
    (mixedResidualInverseFloor m : ℝ) ≤ mixedResidualInverseDiffusion L m i t p ∧
      ‖mixedResidualInverseDiffusion L m i t p‖ ≤ (mixedResidualInverseUpper L m : ℝ) := by
  have hlo : (mixedResidualInverseFloor m : ℝ) ≤ mixedResidualInverseDiffusion L m i t p :=
    le_max_left _ _
  refine ⟨hlo, ?_⟩
  rw [Real.norm_of_nonneg ((mixedResidualInverseFloor m).coe_nonneg.trans hlo)]
  exact max_le (NNReal.coe_le_coe.mpr (mixedResidualInverseFloor_le_upper L m)) (min_le_left _ _)

private noncomputable def clippedCoordinateBracket (lo hi : ℝ) (i : ℕ) :
    Time → Path OmegaPlus → ℝ := fun t p =>
  ∫ r in (0 : ℝ)..(t : ℝ), (max lo (min hi (particleCoordinatePath i p r.toNNReal)))^2

private theorem stronglyAdapted_clippedCoordinateBracket (lo hi : ℝ) (i : ℕ) :
    StronglyAdapted pathFiltration (clippedCoordinateBracket lo hi i) := by
  intro t
  let f (p : Path OmegaPlus) (r : ℝ) := (max lo (min hi (particleCoordinatePath i p r.toNNReal)))^2
  have hX : Continuous (fun pr : Path OmegaPlus × ℝ => (particles (pr.1 pr.2.toNNReal)).val i) :=
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_particles)).comp
      (continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hF : Measurable (Function.uncurry f) :=
    ((continuous_const.max (continuous_const.min hX)).pow 2).measurable
  have hI : Measurable (clippedCoordinateBracket lo hi i t) := by
    have h : Measurable (fun p => ∫ r in Ioc (0 : ℝ) (t : ℝ), f p r) :=
      hF.stronglyMeasurable.integral_prod_right'.measurable
    unfold clippedCoordinateBracket
    simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
    exact h
  have he : clippedCoordinateBracket lo hi i t ∘ (fun p => stopPathAtTime p t) =
      clippedCoordinateBracket lo hi i t := by
    funext p
    unfold clippedCoordinateBracket
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    change (max lo (min hi ((particles ((stopPathAtTime p t) r.toNNReal)).val i)))^2 =
      (max lo (min hi ((particles (p r.toNNReal)).val i)))^2
    simp only [stopPathAtTime_apply,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
  have h := (hI.comp (measurable_stopPathAtTime_pathFiltration (E := OmegaPlus) t)).stronglyMeasurable
  rwa [he] at h

private theorem stronglyAdapted_stoppedMixedResidualCovariance
    (L : AugmentedResidualClocks η (k+1) μ J) (m : ℕ) (i j : Fin (k+1)) :
    StronglyAdapted (augmentedPathFiltration μ)
      (stoppedDiagonalCovariance (mixedResidualInverseDiffusion L m) (mixedResidualInverseClock L m) i j) := by
  by_cases hij : i = j
  · subst j
    let A := clippedCoordinateBracket (mixedResidualInverseFloor m : ℝ) (mixedResidualInverseUpper L m : ℝ) i.val
    have hA : StronglyAdapted (augmentedPathFiltration μ) A :=
      stronglyAdapted_mono μ pathFiltration A (stronglyAdapted_clippedCoordinateBracket _ _ _)
    have hAc (p : Path OmegaPlus) : Continuous (fun t => A t p) := by
      let f (r : ℝ) := (max (mixedResidualInverseFloor m : ℝ) (min (mixedResidualInverseUpper L m : ℝ)
        (particleCoordinatePath i.val p r.toNNReal)))^2
      have hf : Continuous f := ((continuous_const.max (continuous_const.min
        ((particleCoordinatePath i.val p).continuous.comp continuous_real_toNNReal))).pow 2)
      exact (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0).comp
        continuous_subtype_val
    have hStop := hA.stoppedProcess hAc (isStoppingTime_mixedResidualInverseClock L m)
    convert hStop using 1
    funext t p
    rw [stoppedProcess_coeTime_apply]
    simp only [stoppedDiagonalCovariance, ite_true, A, clippedCoordinateBracket]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (min t (mixedResidualInverseClock L m p)).coe_nonneg] at hr
    have hu := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right t (mixedResidualInverseClock L m p))
    simp only [mixedResidualInverseDiffusion, min_eq_left hu, pow_two]
  · have he : stoppedDiagonalCovariance (mixedResidualInverseDiffusion L m)
        (mixedResidualInverseClock L m) i j = fun _ _ => (0 : ℝ) := by
      funext t p
      simp only [stoppedDiagonalCovariance, ite_false, hij]
    rw [he]
    exact stronglyAdapted_const (augmentedPathFiltration μ) (0 : ℝ)

private theorem ae_stoppedMixedResidualCovariance_eq_bracket
    (L : AugmentedResidualClocks η (k+1) μ J)
    (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t))) :
    ∀ᵐ p ∂μ, ∀ m (i j : Fin (k+1)) t,
      stoppedDiagonalCovariance (mixedResidualInverseDiffusion L m) (mixedResidualInverseClock L m) i j t p =
        enhancedParticleBracket i.val j.val (min t (mixedResidualInverseClock L m p)) p := by
  filter_upwards [ae_mixedResidualInverseDiffusion_eq_on_prefix L hStrict] with p hp m i j t
  by_cases hij : i = j
  · subst j
    by_cases hτ : mixedResidualInverseClock L m p = 0
    · simp [stoppedDiagonalCovariance, enhancedParticleBracket, hτ]
    · simp only [stoppedDiagonalCovariance, enhancedParticleBracket, ite_true]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le (min t (mixedResidualInverseClock L m p)).coe_nonneg] at hr
      have hu := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right t (mixedResidualInverseClock L m p))
      change mixedResidualInverseDiffusion L m i r.toNNReal p *
        mixedResidualInverseDiffusion L m i r.toNNReal p =
        (particles (p r.toNNReal)).val i.val * (particles (p r.toNNReal)).val i.val
      rw [hp m i _ (pos_of_ne_zero hτ) hu]
      rfl
  · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [stoppedDiagonalCovariance, enhancedParticleBracket, hij, hv]

/-- The reciprocal and forward stochastic equations hold on each mixed-law
localization, including the zero-time windows. -/
theorem exists_mixedResidualInverseWindow
    [IsProbabilityMeasure μ] (L : AugmentedResidualClocks η (k+1) μ J) (m : ℕ)
    (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t))) :
    Nonempty (StoppedReciprocalDriverPaths μ (augmentedPathFiltration μ)
      (mixedResidualInverseIntegrator L m) (mixedResidualInverseDiffusion L m)
      (mixedResidualInverseClock L m)) := by
  let ℱ := augmentedPathFiltration μ
  let τ := mixedResidualInverseClock L m
  let M := mixedResidualInverseIntegrator L m
  let σ := mixedResidualInverseDiffusion L m
  let C := mixedResidualInverseUpper L m
  have hAmp := ae_mixedResidualAmplitudeClock_bounds L hStrict
  have hJ0 : ∀ᵐ p ∂μ, ∀ i, J i p 0 = 0 := L.ae_clock_agreement.mono fun p hp i =>
    (hp.1 i 0).trans (enhancedParticleResidual_zero η i p)
  have hBound (i : Fin (k+1)) : ∀ᵐ p ∂μ, ∀ t, ‖J i.val p (min t (L.σ m p))‖ ≤ (C : ℝ) := by
    filter_upwards [hJ0,hAmp] with p hz hp t
    rcases eq_zero_or_pos (L.σ m p) with h0 | hpos
    · rw [h0, min_zero, hz i.val, norm_zero]
      exact C.coe_nonneg
    · exact ((hp m hpos _ (min_le_right _ _)).1 i.val i.isLt).trans (level_le_mixedResidualInverseUpper L m)
  have hM (i : Fin (k+1)) : Martingale (M i) ℱ μ := by
    have h := martingale_stop_mixedResidualInverseClock L m (fun t p => J i.val p t)
      (L.stoppedResidual_martingale m i.val i.isLt) (fun p => (J i.val p).continuous) C (hBound i)
    have he : stoppedProcess (fun t p => J i.val p t) (fun p => (τ p : WithTop Time)) = M i := by
      funext t p
      rw [stoppedProcess_coeTime_apply]
      rfl
    exact he ▸ h
  have hM₂ (i : Fin (k+1)) (t : Time) : MemLp (M i t) 2 μ := by
    have hB : ∀ᵐ p ∂μ, ‖M i t p‖ ≤ (C : ℝ) := by
      filter_upwards [hBound i] with p hp
      have hle : τ p ≤ L.σ m p := min_le_left _ _
      have he : min (min t (τ p)) (L.σ m p) = min t (τ p) :=
        min_eq_left ((min_le_right _ _).trans hle)
      simpa only [he, M, mixedResidualInverseIntegrator] using hp (min t (τ p))
    exact (memLp_top_of_bound ((hM i).integrable t).aestronglyMeasurable C hB).mono_exponent le_top
  have hM0 (i : Fin (k+1)) : M i 0 =ᵐ[μ] 0 := by
    filter_upwards [hJ0] with p hp
    simpa only [M, mixedResidualInverseIntegrator, zero_min, Pi.zero_apply] using hp i.val
  have hMstop (i : Fin (k+1)) : ∀ᵐ p ∂μ, ∀ t, M i (min t (τ p)) p = M i t p :=
    Eventually.of_forall fun p t => by simp only [M, mixedResidualInverseIntegrator, τ, min_assoc, min_self]
  have hMc (i : Fin (k+1)) : ∀ᵐ p ∂μ, Continuous (fun t => M i t p) :=
    Eventually.of_forall fun p => (J i.val p).continuous.comp (continuous_id.min continuous_const)
  have hComp (i j : Fin (k+1)) : Martingale (fun t p => M i t p * M j t p -
      stoppedDiagonalCovariance σ τ i j t p) ℱ μ := by
    let V := compensatedResidualProduct (fun i t p => J i p t) i.val j.val
    have hVc (p : Path OmegaPlus) : Continuous (fun t => V t p) :=
      continuous_compensatedResidualProduct _ i.val j.val p (J i.val p).continuous (J j.val p).continuous
    have hVb : ∀ᵐ p ∂μ, ∀ t, ‖V (min t (L.σ m p)) p‖ ≤ (C : ℝ)^2 * (1 + (m : ℝ)) := by
      filter_upwards [hJ0, hAmp, hBound i, hBound j] with p h0 hp hi hj t
      rcases eq_zero_or_pos (L.σ m p) with hz | hpos
      · rw [hz, min_zero]
        have he : V 0 p = 0 := by
          simp only [V, compensatedResidualProduct, h0, zero_mul, zero_sub, neg_eq_zero]
          simp [enhancedParticleBracket]
        rw [he, norm_zero]
        positivity
      · let u := min t (L.σ m p)
        have hu : u ≤ L.σ m p := min_le_right _ _
        have hT : u ≤ (m : Time) := hu.trans (L.clock_le_cap m p)
        have hProd : ‖J i.val p u * J j.val p u‖ ≤ (C : ℝ)^2 := by
          rw [norm_mul, pow_two]
          exact mul_le_mul (hi t) (hj t) (norm_nonneg _) C.coe_nonneg
        have hBracket := norm_enhancedParticleBracket_le_of_trace_bound i.val j.val p u
          (fun r hr => ((hp m hpos r (hr.trans hu)).2).trans (level_le_mixedResidualInverseUpper L m))
        refine (norm_sub_le _ _).trans ?_
        calc
          _ ≤ (C : ℝ)^2 + (C : ℝ)^2 * (m : ℝ) := add_le_add hProd
            (hBracket.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hT) (sq_nonneg _)))
          _ = _ := by ring
    have h := martingale_stop_mixedResidualInverseClock L m V
      (L.stoppedProduct_martingale m i.val j.val i.isLt j.isLt) hVc _ hVb
    apply h.congr (((hM i).stronglyAdapted.mul (hM j).stronglyAdapted).sub
      (stronglyAdapted_stoppedMixedResidualCovariance L m i j))
    intro t
    filter_upwards [ae_stoppedMixedResidualCovariance_eq_bracket L hStrict] with p hp
    rw [stoppedProcess_coeTime_apply]
    change V (min t (τ p)) p = M i t p * M j t p - stoppedDiagonalCovariance σ τ i j t p
    rw [show stoppedDiagonalCovariance σ τ i j t p =
      enhancedParticleBracket i.val j.val (min t (τ p)) p from hp m i j t]
    rfl
  exact exists_stoppedReciprocalDriverPaths μ pathFiltration M σ τ
    (isStoppingTime_mixedResidualInverseClock L m) C (mixedResidualInverseFloor m) (m : Time)
    (mixedResidualInverseFloor_pos m) (mixedResidualInverseClock_le_cap L m)
    hM hM₂ hM0 hMstop hMc (stronglyAdapted_mixedResidualInverseDiffusion L m)
    (fun i => Eventually.of_forall (continuous_mixedResidualInverseDiffusion L m i))
    (fun i => Eventually.of_forall fun p t => mixedResidualInverseDiffusion_bounds L m i t p) hComp

end ISDE
