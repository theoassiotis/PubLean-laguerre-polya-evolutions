import ISDE.Characteristic.ResidualLocalizationAugmented

/-! Simultaneous positive lower bounds on the first finite prefix
of particles, for the reciprocal integrand in §4.2. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal
open MatrixBougerol.RelativeNullAugmentation

/-- The dyadic horizon for a finite-prefix reconstruction. -/
def diffusionStopCap (m : ℕ) : Time := ((2^m : ℕ) : Time)

noncomputable def diffusionStopFloor (a : OmegaPlus) (k m : ℕ) : ℝ :=
  (particles a).val k / ((m:ℝ) + 2)

/-- Before this lower exit the last particle in the chosen prefix
bounds every earlier one from below. -/
noncomputable def diffusionLowerClock (a : OmegaPlus) (k m : ℕ) (p : Path OmegaPlus) : Time :=
  cappedDownwardHitTime (diffusionStopCap m) (diffusionStopFloor a k m) (particleCoordinatePath k p)

theorem stronglyAdapted_particleCoordinate_augmented (μ : Measure (Path OmegaPlus)) (k : ℕ) :
    StronglyAdapted (augmentedPathFiltration μ) (fun t p => particleCoordinatePath k p t) := by
  apply stronglyAdapted_mono μ pathFiltration
  have he : StronglyAdapted pathFiltration (fun t (p : Path OmegaPlus) => p t) :=
    Filtration.stronglyAdapted_natural (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable)
  intro t
  exact ((continuous_apply k).comp (continuous_subtype_val.comp continuous_particles)).comp_stronglyMeasurable (he t)

theorem isStoppingTime_diffusionLowerClock (μ : Measure (Path OmegaPlus)) (a : OmegaPlus) (k m : ℕ) :
    IsStoppingTime (augmentedPathFiltration μ)
      (fun p => (diffusionLowerClock a k m p : WithTop Time)) :=
  isStoppingTime_cappedDownwardHitTime (augmentedPathFiltration μ) (particleCoordinatePath k)
    (stronglyAdapted_particleCoordinate_augmented μ k) _ _

theorem diffusionLowerClock_raw (a : OmegaPlus) (k m : ℕ) (p : Path OmegaPlus) :
    diffusionLowerClock a k m p = boundedClosedExitTime
      (fun t p => particleCoordinatePath k p t - diffusionStopFloor a k m) (diffusionStopCap m) p :=
  (boundedClosedExitTime_eq_cappedDownwardHitTime (particleCoordinatePath k) _ _ p).symm

theorem floor_le_particle_of_le_diffusionLowerClock
    (a : OmegaPlus) (k m : ℕ) (p : Path OmegaPlus) (h₀ : p 0 = a)
    (i : Fin (k+1)) (t : Time) (ht : t ≤ diffusionLowerClock a k m p) :
    diffusionStopFloor a k m ≤ (particles (p t)).val i.val := by
  have hStart : diffusionStopFloor a k m ≤ particleCoordinatePath k p 0 := by
    change (particles a).val k / ((m:ℝ)+2) ≤ (particles (p 0)).val k
    rw [h₀]
    exact div_le_self ((particles a).property.2 k) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [diffusionLowerClock_raw] at ht
  have he := boundedClosedExitTime_nonneg_through
    (fun t p => particleCoordinatePath k p t - diffusionStopFloor a k m) (diffusionStopCap m) p
    ((particleCoordinatePath k p).continuous.sub continuous_const) (sub_nonneg.mpr hStart) t ht
  exact (sub_nonneg.mp he).trans ((particles (p t)).property.1 (Nat.le_of_lt_succ i.isLt))

theorem diffusionStopFloor_pos (a : OmegaPlus) (ha : IsStrict (particles a)) (k m : ℕ) :
    0 < diffusionStopFloor a k m := div_pos (ha.2 k) (by positivity)

theorem antitone_diffusionStopFloor (a : OmegaPlus) (k : ℕ) :
    Antitone (diffusionStopFloor a k) := by
  intro m n hmn
  exact div_le_div_of_nonneg_left ((particles a).property.2 k) (by positivity)
    (add_le_add_left (by exact_mod_cast hmn) 2)

theorem monotone_diffusionStopCap : Monotone diffusionStopCap := by
  intro m n hmn
  unfold diffusionStopCap
  exact_mod_cast (pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 2) hmn)

theorem monotone_diffusionLowerClock (a : OmegaPlus) (k : ℕ) (p : Path OmegaPlus) :
    Monotone (fun m => diffusionLowerClock a k m p) := by
  intro m n hmn
  unfold diffusionLowerClock
  apply ((antitone_cappedDownwardHitTime (diffusionStopCap m) (particleCoordinatePath k p))
    (antitone_diffusionStopFloor a k hmn)).trans
  change cappedDownwardHitTime (diffusionStopCap m) (diffusionStopFloor a k n)
    (particleCoordinatePath k p) ≤ cappedDownwardHitTime (diffusionStopCap n)
      (diffusionStopFloor a k n) (particleCoordinatePath k p)
  rw [cappedDownwardHitTime_prefix _ _ (monotone_diffusionStopCap hmn)]
  exact min_le_right _ _

theorem tendsto_diffusionLowerClock (a : OmegaPlus) (k : ℕ) (p : Path OmegaPlus)
    (hp : ∀ t, IsStrict (particles (p t))) :
    Tendsto (fun m => diffusionLowerClock a k m p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro L
  let X := particleCoordinatePath k p
  obtain ⟨u,hu,huMin⟩ := (isCompact_Icc : IsCompact (Icc (0:Time) L)).exists_isMinOn
    ⟨0,le_rfl,bot_le⟩ X.continuous.continuousOn
  have hpos : 0 < X u := (hp u).2 k
  have hFloor : Tendsto (diffusionStopFloor a k) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hCap : Tendsto diffusionStopCap atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
  filter_upwards [hFloor.eventually (Iio_mem_nhds hpos), (tendsto_atTop.mp hCap (L+1))] with m hm hCapm
  have hlt : L < diffusionStopCap m := (lt_add_one L).trans_le hCapm
  by_contra! hn
  obtain ⟨s,hs,hHit⟩ := (cappedDownwardHitTime_le_iff (diffusionStopCap m)
    (diffusionStopFloor a k m) X hlt).mp hn.le
  exact (not_lt_of_ge ((huMin ⟨bot_le,hs⟩).trans hHit)) hm

/-- Meet the residual amplitude and trace cutoff with the lower particle
cutoff. This gives an actual exhaustion for each fixed finite prefix. -/
noncomputable def diffusionReconstructionClock {η : ℝ} {μ : Measure (Path OmegaPlus)}
    {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ}
    (a : OmegaPlus) (L : AugmentedResidualLocalization η (k+1) μ J) (m : ℕ)
    (p : Path OmegaPlus) : Time :=
  min (L.σ (2^m) p) (diffusionLowerClock a k m p)

theorem isStoppingTime_diffusionReconstructionClock {η : ℝ} {μ : Measure (Path OmegaPlus)}
    {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ} (a : OmegaPlus)
    (L : AugmentedResidualLocalization η (k+1) μ J) (m : ℕ) :
    IsStoppingTime (augmentedPathFiltration μ)
      (fun p => (diffusionReconstructionClock a L m p : WithTop Time)) := by
  simpa only [diffusionReconstructionClock, WithTop.coe_min] using
    (L.isStoppingTime (2^m)).min (isStoppingTime_diffusionLowerClock μ a k m)

theorem diffusionReconstructionClock_le_cap {η : ℝ} {μ : Measure (Path OmegaPlus)}
    {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ} (a : OmegaPlus)
    (L : AugmentedResidualLocalization η (k+1) μ J) (m : ℕ) (p : Path OmegaPlus) :
    diffusionReconstructionClock a L m p ≤ diffusionStopCap m :=
  (min_le_left _ _).trans (L.clock_le_cap (2^m) p)

theorem monotone_diffusionReconstructionClock {η : ℝ} {μ : Measure (Path OmegaPlus)}
    {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ} (a : OmegaPlus)
    (L : AugmentedResidualLocalization η (k+1) μ J) (p : Path OmegaPlus) :
    Monotone (fun m => diffusionReconstructionClock a L m p) :=
  (L.clock_monotone p |>.comp (fun _ _ h => pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 2) h)).min
    (monotone_diffusionLowerClock a k p)

theorem tendsto_diffusionReconstructionClock {η : ℝ} {μ : Measure (Path OmegaPlus)}
    {J : ℕ → Path OmegaPlus → Path ℝ} {k : ℕ} (a : OmegaPlus)
    (L : AugmentedResidualLocalization η (k+1) μ J) (p : Path OmegaPlus)
    (hp : ∀ t, IsStrict (particles (p t))) :
    Tendsto (fun m => diffusionReconstructionClock a L m p) atTop atTop := by
  have h₁ := (L.clock_tendsto p).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
  have h₂ := tendsto_diffusionLowerClock a k p hp
  apply tendsto_atTop.mpr
  intro t
  filter_upwards [tendsto_atTop.mp h₁ t, tendsto_atTop.mp h₂ t] with m hm hn
  exact le_min hm hn

end ISDE
