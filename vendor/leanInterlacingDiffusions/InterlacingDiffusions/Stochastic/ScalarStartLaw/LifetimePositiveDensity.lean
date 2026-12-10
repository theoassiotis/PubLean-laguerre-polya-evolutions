module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKernelPositivity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeSourceKilledPositivity
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeUniformContinuity

/-! Positive density of the actual interior killed diffusion under (R). -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
  (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- The scalar killed row has exactly the null sets of interior Lebesgue
measure at every positive time and every interior start. -/
theorem volume_restrict_absolutelyContinuous_kernel
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N) (hc : c ∈ I)
    (x : I) {t : ℝ≥0} (ht : 0 < t) : volume.restrict I ≪ F.kernel R (x,t) := by
  have hnull (N : Set Ω) (_ : MeasurableSet N) (hN : P N=0) := hNull N hN
  refine F.volume_restrict_absolutelyContinuous_kernel_of_open_support R hnull hc
    (fun y s hs U hU hUI hUne => ?_) ?_ x ht
  · obtain ⟨z,hz⟩ := hUne
    exact F.kernel_pos_of_isOpen R hnull y hs hU ⟨z,hz,hUI hz⟩
  · intro s hs A hA
    apply continuous_iff_continuousAt.mpr
    intro y
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hV := F.kernel_uniform_measureReal_continuity_startTime R hNull y hs ε hε
    have hg : Tendsto (fun z : I => (z,s)) (𝓝 y) (𝓝 (y,s)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    filter_upwards [hg hV] with z hz
    simpa only [Real.dist_eq, Real.norm_eq_abs] using hz A hA

/-- An actual every-start and every-positive-time Borel density can be
chosen strictly positive on the open interval and pointwise speed-symmetric. -/
theorem exists_positive_speed_symmetric_density_of_regular
    (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) :
    ∃ p : (I × {t : ℝ≥0 // 0 < t}) → ℝ → ℝ,
      Measurable (uncurry p) ∧ (∀ q z, 0 ≤ p q z) ∧ (∀ q z, z ∈ I → 0 < p q z) ∧
      (∀ q, Integrable (p q) volume ∧
        F.kernel R (q.1,q.2.val) = volume.withDensity (fun y => ENNReal.ofReal (p q y))) ∧
      ∀ (x y : I) (t : {t : ℝ≥0 // 0 < t}),
        scalarSpeedDensity a b c k x.val * p (x,t) y.val =
          scalarSpeedDensity a b c k y.val * p (y,t) x.val :=
  F.exists_positive_speed_symmetric_density_of_volume_ac R (fun N _ hN => hNull N hN) hc hk
    (fun x _ ht => F.volume_restrict_absolutelyContinuous_kernel R hNull hc x ht)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
