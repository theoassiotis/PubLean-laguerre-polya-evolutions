module

public import LaguerreEvolution.Internal.VectorPicardContinuousConstruction
public import LaguerreEvolution.Internal.VectorPicardFiniteHorizon
import Mathlib.Tactic

/-! A literal UNFROZEN coupled vector Picard limit. Countably many finite
horizons produce genuine global continuity and one all-time convergence event. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

lemma continuous_of_continuous_nat_freezes {E : Type*} [TopologicalSpace E]
    (f : ℝ≥0 → E) (hc : ∀ m : ℕ, Continuous (fun t => f (min t (m : ℝ≥0)))) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨m, htm⟩ := exists_nat_gt t
  have heq : f =ᶠ[𝓝 t] (fun s => f (min s (m : ℝ≥0))) := by
    filter_upwards [Iio_mem_nhds htm] with s hs
    have hsm : s ≤ (m : ℝ≥0) := le_of_lt hs
    rw [min_eq_left hsm]
  exact (hc m).continuousAt.congr_of_eventuallyEq heq

noncomputable def vectorPicardGlobalLimit {Ω : Type*} {d : ℕ}
    (X : ℕ → ℝ≥0 → Ω → Fin d → ℝ) : ℝ≥0 → Ω → Fin d → ℝ :=
  fun t ω i => limsup (fun k => X (k + 1) t ω i) atTop

lemma vectorPicardGlobalLimit_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (d : ℕ) (X : ℕ → ℝ≥0 → Ω → Fin d → ℝ)
    (ha : ∀ k, StronglyAdapted ℱ (X k)) :
    StronglyAdapted ℱ (vectorPicardGlobalLimit X) := by
  intro t
  have hi (i : Fin d) : StronglyMeasurable[ℱ t] (fun ω => vectorPicardGlobalLimit X t ω i) := by
    apply Measurable.stronglyMeasurable
    apply Measurable.limsup
    intro k
    exact ((continuous_apply i).comp_stronglyMeasurable (ha (k + 1) t)).measurable
  let : MeasurableSpace Ω := ℱ t
  have hm : Measurable[ℱ t] (vectorPicardGlobalLimit X t) :=
    Measurable.of_eval fun i => (hi i).measurable
  exact hm.stronglyMeasurable

lemma vectorPicardGlobalLimit_common_paths {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (d : ℕ) (X : ℕ → ℝ≥0 → Ω → Fin d → ℝ)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hinc : ∀ (m : ℕ) i, ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ (m : ℝ≥0),
      ‖X (k + 2) t ω i - X (k + 1) t ω i‖ ≤ 2 * (3 / 4 : ℝ) ^ k) :
    ∀ᵐ ω ∂P, Continuous (fun t => vectorPicardGlobalLimit X t ω) ∧
      ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (vectorPicardGlobalLimit X t ω)) := by
  have hm (m : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t => vectorPicardGlobalLimit X (min t m) ω) ∧
      ∀ t, Tendsto (fun k => X k (min t m) ω) atTop (𝓝 (vectorPicardGlobalLimit X (min t m) ω)) :=
    vectorPicardContinuousLimit_common_paths d X (m : ℝ≥0) hc (hinc m)
  filter_upwards [ae_all_iff.mpr hm] with ω hω
  refine ⟨continuous_of_continuous_nat_freezes (fun t => vectorPicardGlobalLimit X t ω)
    (fun m => (hω m).1), ?_⟩
  intro t
  obtain ⟨m, htm⟩ := exists_nat_gt t
  simpa only [min_eq_left htm.le] using (hω m).2 t

set_option backward.isDefEq.respectTransparency false in
lemma vectorPicardGlobalLimit_mean_square {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (d : ℕ) (X : ℕ → ℝ≥0 → Ω → Fin d → ℝ)
    (ha : ∀ k, StronglyAdapted ℱ (X k)) (h2 : ∀ k i t, MemLp (fun ω => X k t ω i) 2 P)
    (hpath : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (vectorPicardGlobalLimit X t ω)))
    (C : ℝ≥0 → ℝ) (hC : ∀ T, 0 ≤ C T)
    (hgeo : ∀ T k i t, t ≤ T → (∫ ω, (X (k + 1) t ω i - X k t ω i) ^ 2 ∂P) ≤ C T * (1 / 4 : ℝ) ^ k) :
    ∀ T i t, t ≤ T → MemLp (fun ω => vectorPicardGlobalLimit X t ω i) 2 P ∧
      Tendsto (fun k => ∫ ω, (X k t ω i - vectorPicardGlobalLimit X t ω i) ^ 2 ∂P) atTop (𝓝 0) ∧
      ∀ k, (∫ ω, (X k t ω i - vectorPicardGlobalLimit X t ω i) ^ 2 ∂P) ≤ 4 * C T * (1 / 4 : ℝ) ^ k := by
  intro T
  have hpf : ∀ᵐ ω ∂P, ∀ s, Tendsto (fun k => X k (min s T) ω) atTop
      (𝓝 (vectorPicardContinuousLimit X T s ω)) := by
    filter_upwards [hpath] with ω hω s
    exact hω (min s T)
  have hs := vectorPicardContinuousLimit_mean_square ℱ d X T ha h2 hpf (C T) (hC T) (hgeo T)
  intro i t ht
  simpa only [vectorPicardContinuousLimit, vectorPicardGlobalLimit, min_eq_left ht] using hs i t

lemma vectorPicardGlobalLimit_initial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (d : ℕ) (X : ℕ → ℝ≥0 → Ω → Fin d → ℝ) (ξ : Ω → Fin d → ℝ)
    (hinit : ∀ k, X k 0 =ᵐ[P] ξ)
    (hpath : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (vectorPicardGlobalLimit X t ω))) :
    vectorPicardGlobalLimit X 0 =ᵐ[P] ξ := by
  filter_upwards [hpath, ae_all_iff.mpr hinit] with ω hω hi
  have hc : Tendsto (fun k => X k 0 ω) atTop (𝓝 (ξ ω)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hi k).symm)
  exact tendsto_nhds_unique (hω 0) hc

end LaguerreGeneral.Internal
