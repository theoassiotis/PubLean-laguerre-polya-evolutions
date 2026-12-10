module

public import LaguerreEvolution.Internal.VectorPicardUniformIncrements
public import LaguerreEvolution.Internal.PicardContinuousLimit
import Mathlib.Tactic

/-! Literal vector limsup with original-filtration adaptation and a single
common continuous-path/all-time convergence event. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

noncomputable def vectorPicardContinuousLimit {Ω : Type*} {d : ℕ}
    (X : ℕ → ℝ≥0 → Ω → Fin d → ℝ) (T : ℝ≥0) : ℝ≥0 → Ω → Fin d → ℝ :=
  fun t ω i => limsup (fun k => X (k + 1) (min t T) ω i) atTop

lemma vectorPicardContinuousLimit_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (d : ℕ) (X : ℕ → ℝ≥0 → Ω → Fin d → ℝ) (T : ℝ≥0)
    (ha : ∀ k, StronglyAdapted ℱ (X k)) :
    StronglyAdapted ℱ (vectorPicardContinuousLimit X T) := by
  intro t
  have hi (i : Fin d) : StronglyMeasurable[ℱ t] (fun ω => vectorPicardContinuousLimit X T t ω i) :=
    picardContinuousLimit_stronglyAdapted ℱ (fun k s ω => X k s ω i) T
      (fun k s => (continuous_apply i).comp_stronglyMeasurable (ha k s)) t
  let : MeasurableSpace Ω := ℱ t
  have hm : Measurable[ℱ t] (vectorPicardContinuousLimit X T t) :=
    Measurable.of_eval fun i => (hi i).measurable
  exact hm.stronglyMeasurable

lemma vectorPicardContinuousLimit_common_paths {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (d : ℕ) (X : ℕ → ℝ≥0 → Ω → Fin d → ℝ) (T : ℝ≥0)
    (hc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hinc : ∀ i, ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≤ T,
      ‖X (k + 2) t ω i - X (k + 1) t ω i‖ ≤ 2 * (3 / 4 : ℝ) ^ k) :
    ∀ᵐ ω ∂P, Continuous (fun t => vectorPicardContinuousLimit X T t ω) ∧
      ∀ t, Tendsto (fun k => X k (min t T) ω) atTop (𝓝 (vectorPicardContinuousLimit X T t ω)) := by
  have hi (i : Fin d) := picardContinuousLimit_common_paths (fun k t ω => X k t ω i) T
    (fun k => (hc k).mono fun _ h => (continuous_apply i).comp h) (hinc i)
  filter_upwards [ae_all_iff.mpr hi] with ω hω
  refine ⟨continuous_pi fun i => (hω i).1, fun t => ?_⟩
  exact tendsto_pi_nhds.mpr fun i => (hω i).2 t

set_option backward.isDefEq.respectTransparency false in
lemma vectorPicardContinuousLimit_mean_square {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (d : ℕ) (X : ℕ → ℝ≥0 → Ω → Fin d → ℝ) (T : ℝ≥0)
    (ha : ∀ k, StronglyAdapted ℱ (X k)) (h2 : ∀ k i t, MemLp (fun ω => X k t ω i) 2 P)
    (hpath : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k (min t T) ω) atTop
      (𝓝 (vectorPicardContinuousLimit X T t ω)))
    (A : ℝ) (hA : 0 ≤ A)
    (hgeo : ∀ k i t, t ≤ T → (∫ ω, (X (k + 1) t ω i - X k t ω i) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k) :
    ∀ i t, MemLp (fun ω => vectorPicardContinuousLimit X T t ω i) 2 P ∧
      Tendsto (fun k => ∫ ω, (X k (min t T) ω i - vectorPicardContinuousLimit X T t ω i) ^ 2 ∂P) atTop (𝓝 0) ∧
      ∀ k, (∫ ω, (X k (min t T) ω i - vectorPicardContinuousLimit X T t ω i) ^ 2 ∂P) ≤
        4 * A * (1 / 4 : ℝ) ^ k := by
  intro i
  apply picardContinuousLimit_mean_square ℱ (fun k t ω => X k t ω i) T
    (fun k t => (continuous_apply i).comp_stronglyMeasurable (ha k t)) (fun k t => h2 k i t)
  · filter_upwards [hpath] with ω hω t
    exact ((continuous_apply i).tendsto _).comp (hω t)
  · exact hA
  · exact fun k => hgeo k i

end LaguerreGeneral.Internal
