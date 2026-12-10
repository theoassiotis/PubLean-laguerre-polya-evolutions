module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryCompact
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryBilinear
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryRightContinuity
public import InterlacingDiffusions.Analysis.LaplaceUniqueness

/-! The actual interior-lifetime transition law is symmetric in the
source speed measure in its integrated bounded continuous tests. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology BoundedContinuousFunction
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

namespace UncappedSpatialStages

variable (U : UncappedSpatialStages E hB ℱ hBa hind a b)
  (R : ScalarDiffusionRegularOn a b I)

theorem killedBilinear_timeIntegral_symmetry
    (hc : c ∈ I) {k rate : ℝ} (hk : 0 < k) (hRate : 0 < rate)
    (f g : ℝ →ᵇ ℝ)
    (hf : IntegrableOn (fun x => scalarSpeedDensity a b c k x * f x) I)
    (hg : IntegrableOn (fun x => scalarSpeedDensity a b c k x * g x) I) (n : ℕ) :
    (∫ t, killedBilinear I (U.kernel R n) (fun x => scalarSpeedDensity a b c k x * f x) g t
        ∂scalarResolventTimeMeasure rate) =
      ∫ t, killedBilinear I (U.kernel R n) (fun x => scalarSpeedDensity a b c k x * g x) f t
        ∂scalarResolventTimeMeasure rate := by
  let l := E.lower n
  let u := E.upper n
  let D := Ioo l u
  let ρ := scalarResolventTimeMeasure rate
  let F := (U n).horizonFamily
  let m := scalarSpeedDensity a b c k
  let : IsFiniteMeasure ρ := scalarResolventTimeMeasure_isFinite hRate
  have hDI : D ⊆ I := Ioo_subset_Icc_self.trans (E.inside n)
  have hOcc (w : ℝ → ℝ) (hw : IntegrableOn w I) (p : ℝ →ᵇ ℝ) :
      (∫ t, killedBilinear I (U.kernel R n) w p t ∂ρ) =
        ∫ x in D, w x * compactOccupationExpectation F rate p x := by
    rw [killedBilinear_timeIntegral_swap (U.kernel R n) (U.kernel_mass_le_one R n) hw p ρ]
    calc
      _ = ∫ x in D, w x * ∫ t, (∫ y, p y ∂U.kernel R n (x, t.toNNReal)) ∂ρ := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero R.isOpen.measurableSet hDI
        intro x hx
        have he (t : ℝ) : U.kernel R n (x, t.toNNReal) = 0 :=
          U.kernel_eq_zero_of_notMem R n (x, t.toNNReal) hx.2
        simp_rw [he, integral_zero_measure, integral_zero, mul_zero]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := D) measurableSet_Ioo] with x hx
        have he (t : ℝ) : U.kernel R n (x, t.toNNReal) = (F ⟨x, hx⟩).killedLaw t.toNNReal :=
          extendStartKernel_apply_of_mem measurableSet_Ioo _ (x, t.toNNReal) hx
        simp_rw [he]
        rw [compactOccupationExpectation, dite_eq_left hx,
          (F ⟨x, hx⟩).discountOccupation_eq_timeIntegral R hx.1 hx.2 (E.inside n) hRate p]
  obtain ⟨A, C, hAl, huC, hseg⟩ := E.outer_margin R.isOpen R.ordConnected n
  rw [hOcc (fun x => m x * f x) hf g, hOcc (fun x => m x * g x) hg f]
  exact compactOccupationExpectation_speed_symmetry F R hAl
    ((E.lower_initial n).trans (E.upper_initial n)) huC hseg hRate hc hk f g
    f.continuous.continuousOn g.continuous.continuousOn

end UncappedSpatialStages

namespace LifetimeScalarKernelFamily

variable (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

theorem realStartKernel_timeIntegral_speed_symmetry
    (U : UncappedSpatialStages E hB ℱ hBa hind a b)
    (hc : c ∈ I) {k rate : ℝ} (hk : 0 < k) (hRate : 0 < rate)
    (f g : ℝ →ᵇ ℝ)
    (hf : IntegrableOn (fun x => scalarSpeedDensity a b c k x * f x) I)
    (hg : IntegrableOn (fun x => scalarSpeedDensity a b c k x * g x) I) :
    (∫ t, killedBilinear I (F.realStartKernel R) (fun x => scalarSpeedDensity a b c k x * f x) g t
        ∂scalarResolventTimeMeasure rate) =
      ∫ t, killedBilinear I (F.realStartKernel R) (fun x => scalarSpeedDensity a b c k x * g x) f t
        ∂scalarResolventTimeMeasure rate := by
  let ρ := scalarResolventTimeMeasure rate
  let : IsFiniteMeasure ρ := scalarResolventTimeMeasure_isFinite hRate
  have hTime (w : ℝ → ℝ) (hw : IntegrableOn w I) (p : ℝ →ᵇ ℝ) :
      Tendsto (fun n => ∫ t, killedBilinear I (U.kernel R n) w p t ∂ρ) atTop
        (𝓝 (∫ t, killedBilinear I (F.realStartKernel R) w p t ∂ρ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _ => (∫ x in I, ‖w x‖) * ‖p‖)
    · exact Eventually.of_forall fun n =>
        (killedBilinear_measurable (U.kernel R n) hw p).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun t =>
        killedBilinear_norm_le (U.kernel R n) (U.kernel_mass_le_one R n) hw p t
    · exact integrable_const _
    · exact Eventually.of_forall fun t =>
        killedBilinear_tendsto (U.kernel R) (F.realStartKernel R) (U.kernel_mass_le_one R)
          hw p t (Eventually.of_forall fun x => F.integral_uncappedKernel_tendsto R U (x, t.toNNReal) p)
  exact tendsto_nhds_unique
    ((hTime _ hf g).congr (fun n => U.killedBilinear_timeIntegral_symmetry R hc hk hRate f g hf hg n))
    (hTime _ hg f)

private theorem eq_of_signed_timeIntegral_moments {p q : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q)
    {C : ℝ} (hpB : ∀ t, ‖p t‖ ≤ C) (hqB : ∀ t, ‖q t‖ ≤ C)
    (hEq : ∀ n : ℕ, (∫ t, p t ∂scalarResolventTimeMeasure ((n : ℝ) + 1)) =
      ∫ t, q t ∂scalarResolventTimeMeasure ((n : ℝ) + 1))
    {t : ℝ} (ht : 0 < t)
    (hpR : Tendsto p (𝓝[>] t) (𝓝 (p t))) (hqR : Tendsto q (𝓝[>] t) (𝓝 (q t))) :
    p t = q t := by
  have hb {u : ℝ} (hu : ‖u‖ ≤ C) : 0 ≤ u + C ∧ u + C ≤ 2 * C := by
    rw [Real.norm_eq_abs, abs_le] at hu
    constructor <;> linarith only [hu.1, hu.2]
  apply add_right_cancel (b := C)
  apply eq_of_positive_laplace_moments (f := fun s => p s + C) (g := fun s => q s + C)
    (hp.add measurable_const) (hq.add measurable_const) (fun s => hb (hpB s)) (fun s => hb (hqB s))
    _ ht (hpR.add_const C) (hqR.add_const C)
  intro n
  rw [← integral_scalarResolventTimeMeasure, ← integral_scalarResolventTimeMeasure]
  let ρ := scalarResolventTimeMeasure ((n : ℝ) + 1)
  let : IsFiniteMeasure ρ := scalarResolventTimeMeasure_isFinite (by positivity)
  have hpI : Integrable p ρ :=
    (MemLp.of_bound hp.aestronglyMeasurable C (Eventually.of_forall hpB) : MemLp p 1 ρ).integrable le_rfl
  have hqI : Integrable q ρ :=
    (MemLp.of_bound hq.aestronglyMeasurable C (Eventually.of_forall hqB) : MemLp q 1 ρ).integrable le_rfl
  change (∫ s, p s + C ∂ρ) = ∫ s, q s + C ∂ρ
  rw [integral_add hpI (integrable_const C), integral_add hqI (integrable_const C), hEq n]

/-- Actual integrated speed symmetry at every positive observation time.
Both tests can be signed. Their speed-weighted absolute integrability keeps
the claim meaningful on an unbounded interval. -/
theorem realStartKernel_speed_symmetry_of_uncappedStages
    (U : UncappedSpatialStages E hB ℱ hBa hind a b)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (f g : ℝ →ᵇ ℝ)
    (hf : IntegrableOn (fun x => scalarSpeedDensity a b c k x * f x) I)
    (hg : IntegrableOn (fun x => scalarSpeedDensity a b c k x * g x) I) {t : ℝ} (ht : 0 < t) :
    killedBilinear I (F.realStartKernel R) (fun x => scalarSpeedDensity a b c k x * f x) g t =
      killedBilinear I (F.realStartKernel R) (fun x => scalarSpeedDensity a b c k x * g x) f t := by
  let K := F.realStartKernel R
  let p x := scalarSpeedDensity a b c k x * f x
  let q x := scalarSpeedDensity a b c k x * g x
  let C := max ((∫ x in I, ‖p x‖) * ‖g‖) ((∫ x in I, ‖q x‖) * ‖f‖)
  apply eq_of_signed_timeIntegral_moments
    (killedBilinear_measurable K hf g) (killedBilinear_measurable K hg f)
    (C := C)
  · exact fun s => (killedBilinear_norm_le K (F.realStartKernel_mass_le_one R) hf g s).trans (le_max_left _ _)
  · exact fun s => (killedBilinear_norm_le K (F.realStartKernel_mass_le_one R) hg f s).trans (le_max_right _ _)
  · exact fun n => F.realStartKernel_timeIntegral_speed_symmetry R U hc hk (by positivity) f g hf hg
  · exact ht
  · exact killedBilinear_rightContinuous K (F.realStartKernel_mass_le_one R) hf g t
      (Eventually.of_forall fun x => F.integral_realStartKernel_rightContinuous R x t g)
  · exact killedBilinear_rightContinuous K (F.realStartKernel_mass_le_one R) hg f t
      (Eventually.of_forall fun x => F.integral_realStartKernel_rightContinuous R x t f)

/-- Under exact source regularity the lifetime law on the original Brownian
basis satisfies integrated speed symmetry, including time zero. -/
theorem realStartKernel_speed_symmetry
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (f g : ℝ →ᵇ ℝ)
    (hf : IntegrableOn (fun x => scalarSpeedDensity a b c k x * f x) I)
    (hg : IntegrableOn (fun x => scalarSpeedDensity a b c k x * g x) I) (t : ℝ≥0) :
    (∫ x in I, scalarSpeedDensity a b c k x * f x * ∫ y, g y ∂F.realStartKernel R (x, t)) =
      ∫ x in I, scalarSpeedDensity a b c k x * g x * ∫ y, f y ∂F.realStartKernel R (x, t) := by
  by_cases ht : 0 < t
  · obtain ⟨U⟩ := exists_uncappedSpatialStages_of_regular hB ℱ hBa hind hnull R hc E
    have he := F.realStartKernel_speed_symmetry_of_uncappedStages R U hc hk f g hf hg
      (t := (t : ℝ)) ht
    simpa only [killedBilinear, Real.toNNReal_coe] using he
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
    subst t
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem R.isOpen.measurableSet] with x hx
    have he : F.realStartKernel R (x, (0 : ℝ≥0)) = Measure.dirac x :=
      (extendStartKernel_apply_of_mem R.isOpen.measurableSet (F.kernel R) (x, 0) hx).trans
        (F.kernel_zero R ⟨x, hx⟩)
    rw [he, integral_dirac, integral_dirac]
    ring

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
