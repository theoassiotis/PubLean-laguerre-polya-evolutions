module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMeasure

/-! A simultaneous density of the actual killed kernel and its weighted
symmetry for product-almost every pair of states at each positive time. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

private theorem map_swap_withDensity (d : ℝ × ℝ → ℝ≥0∞) (hd : Measurable d) :
    Measure.map Prod.swap ((volume.prod volume).withDensity d) =
      (volume.prod volume).withDensity (d ∘ Prod.swap) := by
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  have hS : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) μ μ :=
    Measure.measurePreserving_swap
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_swap hA, withDensity_apply _ (measurable_swap hA),
    withDensity_apply _ hA, ← lintegral_indicator (measurable_swap hA), ← lintegral_indicator hA]
  calc
    _ = ∫⁻ z, (A.indicator (d ∘ Prod.swap)) (Prod.swap z) ∂μ := by
      apply lintegral_congr
      intro z
      by_cases hz : Prod.swap z ∈ A
      · have hp : z ∈ Prod.swap ⁻¹' A := hz
        rw [indicator_of_mem hp, indicator_of_mem hz, comp_apply, Prod.swap_swap]
      · have hp : z ∉ Prod.swap ⁻¹' A := hz
        rw [indicator_of_notMem hp, indicator_of_notMem hz]
    _ = _ := hS.lintegral_comp ((hd.comp measurable_swap).indicator hA)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}

namespace LifetimeScalarKernelFamily

variable (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind)
  (R : ScalarDiffusionRegularOn a b I)

/-- A jointly measurable Lebesgue density of the actual lifetime kernel,
with its original law at every real start and strictly positive time. -/
theorem exists_realStart_positive_time_density :
    ∃ d : (ℝ × {t : ℝ≥0 // 0 < t}) → ℝ → ℝ, Measurable (uncurry d) ∧
      (∀ q y, 0 ≤ d q y) ∧ ∀ q, Integrable (d q) volume ∧
        F.realStartKernel R (q.1, q.2.val) = volume.withDensity (fun y => ENNReal.ofReal (d q y)) := by
  let L : Kernel (ℝ × {t : ℝ≥0 // 0 < t}) ℝ :=
    ⟨fun q => F.realStartKernel R (q.1, q.2.val),
      (F.realStartKernel R).measurable.comp
        (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))⟩
  let : IsFiniteKernel L :=
    ⟨⟨1, ENNReal.one_lt_top, fun q => F.realStartKernel_mass_le_one R (q.1, q.2.val)⟩⟩
  apply exists_joint_real_lebesgue_density L
  intro q
  change F.realStartKernel R (q.1, q.2.val) ≪ volume
  by_cases hx : q.1 ∈ I
  · rw [F.realStartKernel_apply_of_mem R (q.1, q.2.val) hx]
    exact DriftTilt.lifetimeKilledLaw_absolutelyContinuous_of_regular (F.interior ⟨q.1, hx⟩) R q.2.property
  · rw [F.realStartKernel_apply_of_notMem R (q.1, q.2.val) hx]
    exact fun _ _ => rfl

/-- The genuine weighted pair law has the literal weighted density for
every measurable choice of the transition-density rows. -/
theorem speedPairMeasure_eq_density
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (t : ℝ≥0)
    (d : ℝ → ℝ → ℝ≥0∞) (hd : Measurable (uncurry d))
    (hrow : ∀ x, F.realStartKernel R (x, t) = volume.withDensity (d x)) :
    F.speedPairMeasure R k t = (volume.prod volume).withDensity
      (fun z : ℝ × ℝ => ENNReal.ofReal (scalarSpeedWeight a b I c k z.1) * d z.1 z.2) := by
  let C : Kernel ℝ ℝ := Kernel.const ℝ volume
  have he : F.realTimeKernel R t = C.withDensity d := by
    apply Kernel.ext
    intro x
    rw [Kernel.withDensity_apply C hd]
    exact hrow x
  let : IsFiniteKernel (C.withDensity d) := he ▸ F.realTimeKernel_finite R t
  have hm := (scalarSpeedWeight_measurable R hc hk).ennreal_ofReal
  rw [speedPairMeasure, he, scalarSpeedMeasure, Measure.withDensity_compProd_withDensity hm hd]
  change (volume ⊗ₘ Kernel.const ℝ volume).withDensity _ = _
  rw [Measure.compProd_const]

/-- Weighted symmetry of a measurable set of rows is an equality for
product-almost every pair. No exceptional set of starts is discarded in
the density representation of the original kernel rows. -/
theorem density_speed_symmetry_ae
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (hc : c ∈ I) {k : ℝ} (hk : 0 < k) (t : ℝ≥0)
    (d : ℝ → ℝ → ℝ≥0∞) (hd : Measurable (uncurry d))
    (hrow : ∀ x, F.realStartKernel R (x, t) = volume.withDensity (d x)) :
    ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume),
      ENNReal.ofReal (scalarSpeedWeight a b I c k z.1) * d z.1 z.2 =
        ENNReal.ofReal (scalarSpeedWeight a b I c k z.2) * d z.2 z.1 := by
  let D : ℝ × ℝ → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (scalarSpeedWeight a b I c k z.1) * d z.1 z.2
  have hD : Measurable D :=
    (((scalarSpeedWeight_measurable R hc hk).ennreal_ofReal).comp measurable_fst).mul hd
  have he : Measure.map Prod.swap ((volume.prod volume).withDensity D) =
      (volume.prod volume).withDensity D := by
    rw [← F.speedPairMeasure_eq_density R hc hk t d hd hrow]
    exact F.speedPairMeasure_swap R hnull hc hk t
  rw [map_swap_withDensity D hD] at he
  exact ((withDensity_eq_iff_of_sigmaFinite
    (hD.comp measurable_swap).aemeasurable hD.aemeasurable).mp he).symm

end LifetimeScalarKernelFamily
end InterlacingDiffusions.Stochastic.ScalarStartLaw
