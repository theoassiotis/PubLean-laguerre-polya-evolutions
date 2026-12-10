module

public import LaguerreEvolution.Internal.AdaptedTimePrimitive

/-!
# Continuous adapted ordinary primitives without moment assumptions

The actual upstream primitive is the limit of left time sums and therefore
retains adaptation in the original filtration, including on exceptional
paths. This module assembles its complete characterization and records the
ordinary fundamental theorem of calculus on positive real times.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal

namespace MatrixBougerol.ContinuousAdaptedPrimitive

/-- The true upstream primitive is adapted, starts at zero, and on one
full-measure event is continuous and equals every actual time integral.
Pathwise local integrability is produced from continuity. -/
theorem adaptedTimePrimitive_joint_spec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    StronglyAdapted ℱ (adaptedTimePrimitive K) ∧ (adaptedTimePrimitive K 0 = 0) ∧
      ∀ᵐ ω ∂P, Continuous (fun t => adaptedTimePrimitive K t ω) ∧
        (∀ T, adaptedTimePrimitive K T ω = ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω) ∧
        ∀ s t : ℝ, IntervalIntegrable (fun r : ℝ => K r.toNNReal ω) volume s t := by
  refine ⟨adaptedTimePrimitive_stronglyAdapted ℱ K hKa, adaptedTimePrimitive_zero K, ?_⟩
  filter_upwards [(adaptedTimePrimitive_spec P K hKc).1,
    (adaptedTimePrimitive_spec P K hKc).2, hKc] with ω he hc hK
  exact ⟨hc, he, fun s t => (hK.comp continuous_real_toNNReal).intervalIntegrable s t⟩

theorem exists_continuous_adapted_primitive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∃ A : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ A ∧ (A 0 = 0) ∧
      ∀ᵐ ω ∂P, Continuous (fun t => A t ω) ∧
        (∀ T, A T ω = ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω) ∧
        ∀ s t : ℝ, IntervalIntegrable (fun r : ℝ => K r.toNNReal ω) volume s t :=
  ⟨adaptedTimePrimitive K, adaptedTimePrimitive_joint_spec P ℱ K hKa hKc⟩

/-- The real-time extension of the actual adapted primitive has the expected
ordinary derivative at positive times. No two-sided derivative is asserted at zero. -/
theorem adaptedTimePrimitive_hasDerivAt_pos {Ω : Type*}
    (K : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous (fun t => K t ω))
    (T : ℝ≥0) (hT : 0 < T) :
    HasDerivAt (fun r : ℝ => adaptedTimePrimitive K r.toNNReal ω) (K T ω) (T : ℝ) := by
  let f := fun r : ℝ => K r.toNNReal ω
  have hf : Continuous f := hc.comp continuous_real_toNNReal
  have hd := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := (T : ℝ))
    (hf.intervalIntegrable 0 T) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he : (fun r : ℝ => adaptedTimePrimitive K r.toNNReal ω) =ᶠ[𝓝 (T : ℝ)]
      (fun r : ℝ => ∫ u in (0 : ℝ)..r, f u) := by
    have hTr : (0 : ℝ) < T := hT
    filter_upwards [Ioi_mem_nhds hTr] with r hr
    rw [adaptedTimePrimitive_eq_integral K ω hc,
      Real.coe_toNNReal r (le_of_lt hr)]
    exact (intervalIntegral.integral_of_le (le_of_lt hr)).symm
  simpa only [f, Real.toNNReal_coe] using hd.congr_of_eventuallyEq he

theorem adaptedTimePrimitive_hasDerivAt_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K : ℝ≥0 → Ω → ℝ)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ (T : ℝ≥0), 0 < T →
      HasDerivAt (fun r : ℝ => adaptedTimePrimitive K r.toNNReal ω) (K T ω) (T : ℝ) :=
  hKc.mono fun ω hc T hT => adaptedTimePrimitive_hasDerivAt_pos K ω hc T hT

end MatrixBougerol.ContinuousAdaptedPrimitive
