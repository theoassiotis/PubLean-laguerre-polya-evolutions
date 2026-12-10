module

public import LaguerreEvolution.Internal.PicardUniformIncrements
public import LaguerreEvolution.Internal.MeanSquareGeometricLimit
import Mathlib.Tactic

/-! Literal original-filtration limit of the Picard family frozen at T.
The common-event continuous-path and fixed-time L² characterizations are proved. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

noncomputable def picardContinuousLimit {Ω : Type*} (X : ℕ → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  fun t ω => limsup (fun n => X (n + 1) (min t T) ω) atTop

lemma picardContinuousLimit_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ha : ∀ n, StronglyAdapted ℱ (X n)) :
    StronglyAdapted ℱ (picardContinuousLimit X T) := by
  intro t
  exact (Measurable.limsup (fun n =>
    ((ha (n + 1) (min t T)).mono (ℱ.mono (min_le_left _ _))).measurable)).stronglyMeasurable

lemma picardContinuousLimit_common_paths {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => X n t ω))
    (hinc : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t ≤ T,
      ‖X (n + 2) t ω - X (n + 1) t ω‖ ≤ 2 * (3 / 4 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, Continuous (fun t => picardContinuousLimit X T t ω) ∧
      ∀ t, Tendsto (fun n => X n (min t T) ω) atTop (𝓝 (picardContinuousLimit X T t ω)) := by
  filter_upwards [hinc, ae_all_iff.mpr hc] with ω hi hcω
  have h := continuous_limsup_of_summable_increments (fun n t => X (n + 1) (min t T) ω)
    (fun n => (hcω (n + 1)).comp (continuous_id.min continuous_const))
    (fun n => 2 * (3 / 4 : ℝ) ^ n)
    ((summable_geometric_of_norm_lt_one (by norm_num : ‖(3 / 4 : ℝ)‖ < 1)).mul_left 2)
    (hi.mono fun n hn t => hn (min t T) (min_le_right _ _))
  exact ⟨h.1, fun t => (tendsto_add_atTop_iff_nat 1).mp (h.2 t)⟩

set_option backward.isDefEq.respectTransparency false in
lemma picardContinuousLimit_mean_square {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ha : ∀ n, StronglyAdapted ℱ (X n)) (h2 : ∀ n t, MemLp (X n t) 2 P)
    (hpath : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => X n (min t T) ω) atTop
      (𝓝 (picardContinuousLimit X T t ω)))
    (A : ℝ) (hA : 0 ≤ A)
    (hgeo : ∀ n t, t ≤ T → (∫ ω, (X (n + 1) t ω - X n t ω) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ n) :
    ∀ t, MemLp (picardContinuousLimit X T t) 2 P ∧
      Tendsto (fun n => ∫ ω, (X n (min t T) ω - picardContinuousLimit X T t ω) ^ 2 ∂P) atTop (𝓝 0) ∧
      ∀ n, (∫ ω, (X n (min t T) ω - picardContinuousLimit X T t ω) ^ 2 ∂P) ≤
        4 * A * (1 / 4 : ℝ) ^ n := by
  intro t
  obtain ⟨Z, hZ2, hlim, hbound⟩ := @mean_square_geometric_limit Ω mΩ P
    (fun n => X n (min t T)) (fun n => h2 n _) A hA (fun n => hgeo n _ (min_le_right _ _))
  have hm := real_tendstoInMeasure_of_mean_square_tendsto (fun n => X n (min t T)) Z
    (fun n => (h2 n _).sub hZ2) hlim
  have hp : ∀ᵐ ω ∂P, Tendsto (fun n => X n (min t T) ω) atTop
      (𝓝 (picardContinuousLimit X T t ω)) := hpath.mono fun _ h => h t
  have heq : picardContinuousLimit X T t =ᵐ[P] Z := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae (fun n => ((ha n _).mono (ℱ.le _)).aestronglyMeasurable) hp) hm
  have he (n) : (∫ ω, (X n (min t T) ω - picardContinuousLimit X T t ω) ^ 2 ∂P) =
      ∫ ω, (X n (min t T) ω - Z ω) ^ 2 ∂P := by
    apply integral_congr_ae
    filter_upwards [heq] with ω hω
    rw [hω]
  exact ⟨(memLp_congr_ae heq).mpr hZ2, by simpa only [he] using hlim,
    fun n => by rw [he]; exact hbound n⟩

end LaguerreGeneral.Internal
