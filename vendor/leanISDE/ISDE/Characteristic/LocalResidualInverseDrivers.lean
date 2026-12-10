import ISDE.Characteristic.ResidualDiffusionStops
import ISDE.Probability.ContinuousMartingaleInverse

/-! The reciprocal integrand construction for a finite prefix of
enhanced residuals, with one bounded positive localization. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal

private theorem martingale_stop_diffusionLowerClock {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    (a : OmegaPlus) (k m : ℕ) (M : Time → Path OmegaPlus → ℝ)
    (hM : Martingale M (augmentedPathFiltration μ) μ)
    (hMc : ∀ p, Continuous (fun t => M t p))
    (C : ℝ) (hC : ∀ᵐ p ∂μ, ∀ t, ‖M t p‖ ≤ C) :
    Martingale (stoppedProcess M (fun p => (diffusionLowerClock a k m p : WithTop Time)))
      (augmentedPathFiltration μ) μ := by
  let q (t : Time) (p : Path OmegaPlus) := particleCoordinatePath k p t - diffusionStopFloor a k m
  have hqa : StronglyAdapted (augmentedPathFiltration μ) q := fun t =>
    (stronglyAdapted_particleCoordinate_augmented μ k t).sub stronglyMeasurable_const
  have hqc : ∀ᵐ p ∂μ, Continuous (fun t => q t p) :=
    Eventually.of_forall fun p => (particleCoordinatePath k p).continuous.sub continuous_const
  have h := Finite.martingale_closedExitStopped (augmentedPathFiltration μ) q hqa hqc
    (diffusionStopCap m) M hM (Eventually.of_forall hMc) C hC
  apply h.congr (hM.stronglyAdapted.stoppedProcess hMc (isStoppingTime_diffusionLowerClock μ a k m))
  intro t
  filter_upwards [Finite.ae_closedExitStopped_eq q (diffusionStopCap m) hqc M (Eventually.of_forall hMc)] with p hp
  rw [hp t, stoppedProcess_coeTime_apply, diffusionLowerClock_raw]

private theorem martingale_stop_diffusionReconstructionClock
    {η : ℝ} {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ}
    (a : OmegaPlus) (L : AugmentedResidualLocalization η (k+1) μ J) (m : ℕ)
    (M : Time → Path OmegaPlus → ℝ)
    (hM : Martingale (stoppedProcess M (fun p => (L.σ (2^m) p : WithTop Time)))
      (augmentedPathFiltration μ) μ)
    (hMc : ∀ p, Continuous (fun t => M t p))
    (C : ℝ) (hC : ∀ᵐ p ∂μ, ∀ t, ‖M (min t (L.σ (2^m) p)) p‖ ≤ C) :
    Martingale (stoppedProcess M (fun p => (diffusionReconstructionClock a L m p : WithTop Time)))
      (augmentedPathFiltration μ) μ := by
  let M₀ := stoppedProcess M (fun p => (L.σ (2^m) p : WithTop Time))
  have hc (p : Path OmegaPlus) : Continuous (fun t => M₀ t p) := by
    simp only [M₀, stoppedProcess_coeTime_apply]
    exact (hMc p).comp (continuous_id.min continuous_const)
  have hb : ∀ᵐ p ∂μ, ∀ t, ‖M₀ t p‖ ≤ C := by
    simpa only [M₀, stoppedProcess_coeTime_apply] using hC
  have he :
      stoppedProcess M₀ (fun p => (diffusionLowerClock a k m p : WithTop Time)) =
        stoppedProcess M (fun p => (diffusionReconstructionClock a L m p : WithTop Time)) := by
    funext t p
    simp only [M₀, stoppedProcess_coeTime_apply, diffusionReconstructionClock,
      min_assoc, min_comm (diffusionLowerClock a k m p) (L.σ (2^m) p)]
  rw [← he]
  exact martingale_stop_diffusionLowerClock a k m M₀ hM hc C hb

private theorem ae_residualAmplitudeClock_bounds
    {η : ℝ} {μ : Measure (Path OmegaPlus)}
    {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ}
    (L : AugmentedResidualLocalization η (k+1) μ J) (m : ℕ)
    (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t))) :
    ∀ᵐ p ∂μ, ∀ r ≤ L.σ (2^m) p,
      (∀ i < k+1, ‖J i p r‖ ≤ L.R (2^m)) ∧ (gamma (p r) : ℝ) ≤ L.R (2^m) := by
  filter_upwards [L.ae_agreement,hStrict] with p hp hs t ht
  obtain ⟨hJ,_,hClk⟩ := hp
  have h := hClk (2^m)
  rw [h.2] at ht
  have hb := residualTraceSize_bounds (k+1) (enhancedParticleResidual η) p
    (fun i _ => continuous_enhancedParticleResidual_along_strict η i p hs)
    (fun i _ => enhancedParticleResidual_zero η i p) h.1 _ t ht
  exact ⟨fun i hi => hJ i t ▸ hb.1 i hi,hb.2⟩

/-- The stopped diffusion coefficient read from the actual enhanced
particle coordinate. -/
noncomputable def stoppedResidualDiffusion
    {η : ℝ} {μ : Measure (Path OmegaPlus)} {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ}
    (a : OmegaPlus) (L : AugmentedResidualLocalization η (k+1) μ J) (m : ℕ)
    (i : Fin (k+1)) (t : Time) (p : Path OmegaPlus) : ℝ :=
  particleCoordinatePath i.val p (min t (diffusionReconstructionClock a L m p))

/-- The exact stopped enhanced residual used as the reciprocal
stochastic integral's integrator. -/
noncomputable def stoppedResidualIntegrator
    {η : ℝ} {μ : Measure (Path OmegaPlus)} {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ}
    (a : OmegaPlus) (L : AugmentedResidualLocalization η (k+1) μ J) (m : ℕ)
    (i : Fin (k+1)) (t : Time) (p : Path OmegaPlus) : ℝ :=
  J i.val p (min t (diffusionReconstructionClock a L m p))

private theorem stoppedDiagonalCovariance_eq_enhancedParticleBracket
    {η : ℝ} {μ : Measure (Path OmegaPlus)} {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ}
    (a : OmegaPlus) (L : AugmentedResidualLocalization η (k+1) μ J) (m : ℕ)
    (i j : Fin (k+1)) (t : Time) (p : Path OmegaPlus) :
    stoppedDiagonalCovariance (stoppedResidualDiffusion a L m)
      (diffusionReconstructionClock a L m) i j t p =
      enhancedParticleBracket i.val j.val (min t (diffusionReconstructionClock a L m p)) p := by
  let τ := diffusionReconstructionClock a L m p
  by_cases hij : i = j
  · subst j
    simp only [stoppedDiagonalCovariance, enhancedParticleBracket, ite_true]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (min t τ).coe_nonneg] at hr
    have hrt : r.toNNReal ≤ τ :=
      (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _)
    change r.toNNReal ≤ diffusionReconstructionClock a L m p at hrt
    simp only [stoppedResidualDiffusion, min_eq_left hrt]
    rfl
  · have hv : i.val ≠ j.val := fun he => hij (Fin.ext he)
    simp [stoppedDiagonalCovariance, enhancedParticleBracket, hij, hv]

/-- A fixed finite prefix of stopped residuals is an L² martingale family
with bracket (122) stopped at the common localized clock. -/
theorem stoppedResidualIntegrator_data
    {η : ℝ} {μ : Measure (Path OmegaPlus)} [IsProbabilityMeasure μ]
    {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ}
    (a : OmegaPlus) (L : AugmentedResidualLocalization η (k+1) μ J) (m : ℕ)
    (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t))) :
    let M := stoppedResidualIntegrator a L m
    let σ := stoppedResidualDiffusion a L m
    let τ := diffusionReconstructionClock a L m
    (∀ i, Martingale (M i) (augmentedPathFiltration μ) μ) ∧
    (∀ i t, MemLp (M i t) 2 μ) ∧
    ∀ i j, Martingale (fun t p => M i t p * M j t p -
      stoppedDiagonalCovariance σ τ i j t p) (augmentedPathFiltration μ) μ := by
  let M := stoppedResidualIntegrator a L m
  let R := L.R (2^m)
  let T := diffusionStopCap m
  let τ := diffusionReconstructionClock a L m
  have hB := ae_residualAmplitudeClock_bounds L m hStrict
  have hM (i : Fin (k+1)) : Martingale (M i) (augmentedPathFiltration μ) μ := by
    have h := martingale_stop_diffusionReconstructionClock a L m (fun t p => J i.val p t)
      (L.stoppedResidual_martingale (2^m) i.val i.isLt) (fun p => (J i.val p).continuous) R
      (hB.mono fun p hp t => (hp _ (min_le_right _ _)).1 i.val i.isLt)
    have he : stoppedProcess (fun t p => J i.val p t)
        (fun p => (τ p : WithTop Time)) = M i := by
      funext t p
      rw [stoppedProcess_coeTime_apply]
      rfl
    exact he ▸ h
  refine ⟨hM,fun i t => ?_,fun i j => ?_⟩
  · have hR : ∀ᵐ p ∂μ, ‖M i t p‖ ≤ R := by
      filter_upwards [hB] with p hp
      have ht : min t (τ p) ≤ L.σ (2^m) p := (min_le_right _ _).trans (min_le_left _ _)
      exact (hp _ ht).1 i.val i.isLt
    exact (memLp_top_of_bound (hM i |>.integrable t).aestronglyMeasurable R hR).mono_exponent le_top
  · let V := compensatedResidualProduct (fun i t p => J i p t) i.val j.val
    have hVc (p : Path OmegaPlus) : Continuous (fun t => V t p) :=
      continuous_compensatedResidualProduct _ i.val j.val p (J i.val p).continuous (J j.val p).continuous
    have hVb : ∀ᵐ p ∂μ, ∀ t, ‖V (min t (L.σ (2^m) p)) p‖ ≤ R^2+R^2*(T:ℝ) := by
      filter_upwards [hB] with p hp t
      let u := min t (L.σ (2^m) p)
      have hu : u ≤ L.σ (2^m) p := min_le_right _ _
      have hU : u ≤ T := hu.trans (L.clock_le_cap (2^m) p)
      have hR : 0 ≤ R := (gamma (p 0)).coe_nonneg.trans (hp 0 bot_le).2
      have hProd : ‖J i.val p u * J j.val p u‖ ≤ R^2 := by
        rw [norm_mul,pow_two]
        exact mul_le_mul ((hp u hu).1 i.val i.isLt) ((hp u hu).1 j.val j.isLt) (norm_nonneg _) hR
      have hBracket := norm_enhancedParticleBracket_le_of_trace_bound i.val j.val p u
        (fun v hv => (hp v (hv.trans hu)).2)
      exact (norm_sub_le _ _).trans (add_le_add hProd (hBracket.trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hU) (sq_nonneg R))))
    have h := martingale_stop_diffusionReconstructionClock a L m V
      (L.stoppedProduct_martingale (2^m) i.val j.val i.isLt j.isLt) hVc _ hVb
    have he : stoppedProcess V (fun p => (τ p : WithTop Time)) =
        (fun t p => M i t p * M j t p -
          stoppedDiagonalCovariance (stoppedResidualDiffusion a L m) τ i j t p) := by
      funext t p
      rw [stoppedProcess_coeTime_apply, stoppedDiagonalCovariance_eq_enhancedParticleBracket]
      rfl
    exact he ▸ h

theorem stoppedResidualDiffusion_data
    {η : ℝ} {μ : Measure (Path OmegaPlus)}
    {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ}
    (a : OmegaPlus) (L : AugmentedResidualLocalization η (k+1) μ J) (m : ℕ)
    (h₀ : ∀ᵐ p ∂μ, p 0 = a) (hStrict : ∀ᵐ p ∂μ, ∀ t, IsStrict (particles (p t))) :
    ∀ i, StronglyAdapted (augmentedPathFiltration μ) (stoppedResidualDiffusion a L m i) ∧
      (∀ p, Continuous (fun t => stoppedResidualDiffusion a L m i t p)) ∧
      ∀ᵐ p ∂μ, ∀ t, diffusionStopFloor a k m ≤ stoppedResidualDiffusion a L m i t p ∧
        ‖stoppedResidualDiffusion a L m i t p‖ ≤ (L.R (2^m)).toNNReal := by
  intro i
  let τ := diffusionReconstructionClock a L m
  refine ⟨?_,fun p => (particleCoordinatePath i.val p).continuous.comp (continuous_id.min continuous_const),?_⟩
  · have h := (stronglyAdapted_particleCoordinate_augmented μ i.val).stoppedProcess
      (fun p => (particleCoordinatePath i.val p).continuous) (isStoppingTime_diffusionReconstructionClock a L m)
    have he : stoppedProcess (fun t p => particleCoordinatePath i.val p t)
        (fun p => (τ p : WithTop Time)) = stoppedResidualDiffusion a L m i := by
      funext t p
      rw [stoppedProcess_coeTime_apply]
      rfl
    exact he ▸ h
  · filter_upwards [h₀,ae_residualAmplitudeClock_bounds L m hStrict] with p hp hb t
    let u := min t (τ p)
    have hu : u ≤ τ p := min_le_right _ _
    have hA : u ≤ L.σ (2^m) p := hu.trans (min_le_left _ _)
    have hB : u ≤ diffusionLowerClock a k m p := hu.trans (min_le_right _ _)
    exact ⟨floor_le_particle_of_le_diffusionLowerClock a k m p hp i u hB,
      (norm_particle_le_trace (p u) i.val).trans ((hb u hA).2.trans (Real.le_coe_toNNReal _))⟩

@[simp] theorem stoppedResidualIntegrator_stop
    {η : ℝ} {μ : Measure (Path OmegaPlus)} {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ}
    (a : OmegaPlus) (L : AugmentedResidualLocalization η (k+1) μ J) (m : ℕ)
    (i : Fin (k+1)) (t : Time) (p : Path OmegaPlus) :
    stoppedResidualIntegrator a L m i (min t (diffusionReconstructionClock a L m p)) p =
      stoppedResidualIntegrator a L m i t p := by
  rw [stoppedResidualIntegrator, min_assoc, min_self]
  rfl

end ISDE
