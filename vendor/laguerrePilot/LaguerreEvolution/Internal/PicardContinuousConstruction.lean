module

public import LaguerreEvolution.Internal.PicardContinuousLimit
public import LaguerreEvolution.Internal.PicardMeanSquareConvergence
import Mathlib.Tactic

/-! From initial data: one original-filtration continuous adapted Picard limit
on the explicit positive horizon. The entire actual family contract is retained.
Passing the SDE equation to this limit is a subsequent obligation. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_lipschitz_picard_continuous_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0) (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P) :
    let T := picardContractionHorizon Lb Lσ
    let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
    ∃ X I : ℕ → ℝ≥0 → Ω → ℝ,
      ((X 0 = (fun _ => ξ) ∧
      (∀ n, StronglyAdapted ℱ (X n) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => X n t ω)) ∧
        (∀ t, MemLp (X n t) 2 P) ∧ (X n 0 =ᵐ[P] ξ)) ∧
      (∀ n, StronglyAdapted ℱ (I n) ∧ Martingale (I n) ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => I n t ω)) ∧ (∀ t, MemLp (I n t) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X n t ω)) T ∧
            I n T =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
        (∀ T, (∫ ω, I n T ω ∂P) = 0) ∧
        ∀ T, (∫ ω, I n T ω ^ 2 ∂P) ≤ (Cσ : ℝ) ^ 2 * T) ∧
      (∀ᵐ ω ∂P, ∀ n T, X (n + 1) T ω = ξ ω +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X n r.toNNReal ω)) + I n T ω) ∧
      (∀ n T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X n t ω)) T ∧
          (fun ω => X (n + 1) T ω - X (n + 1) 0 ω -
            ∫ r in Ioc (0 : ℝ) (T : ℝ), b (X n r.toNNReal ω)) =ᵐ[P]
              itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
      ∀ n T, (∫ ω, (X (n + 1) T ω - ξ ω) ^ 2 ∂P) ≤
        2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T) ∧
      (∀ n t, t ≤ T → (∫ ω, (X (n + 1) t ω - X n t ω) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ n) ∧
      ∀ t, t ≤ T → ∃ Z : Ω → ℝ, StronglyMeasurable[ℱ t] Z ∧ MemLp Z 2 P ∧
        Tendsto (fun n => ∫ ω, (X n t ω - Z ω) ^ 2 ∂P) atTop (𝓝 0) ∧
        ∀ n, (∫ ω, (X n t ω - Z ω) ^ 2 ∂P) ≤ 4 * A * (1 / 4 : ℝ) ^ n) ∧
      StronglyAdapted ℱ (picardContinuousLimit X T) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => picardContinuousLimit X T t ω) ∧
        ∀ t, Tendsto (fun n => X n (min t T) ω) atTop (𝓝 (picardContinuousLimit X T t ω))) ∧
      (picardContinuousLimit X T 0 =ᵐ[P] ξ) ∧
      ∀ t, MemLp (picardContinuousLimit X T t) 2 P ∧
        Tendsto (fun n => ∫ ω, (X n (min t T) ω - picardContinuousLimit X T t ω) ^ 2 ∂P) atTop (𝓝 0) ∧
        ∀ n, (∫ ω, (X n (min t T) ω - picardContinuousLimit X T t ω) ^ 2 ∂P) ≤
          4 * A * (1 / 4 : ℝ) ^ n := by
  dsimp only
  let T := picardContractionHorizon Lb Lσ
  let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
  obtain ⟨X, I, hfamily, hgeo, hfixed⟩ := exists_bounded_lipschitz_picard_mean_square_limit
    hB ℱ hBa hind b σ Lb Lσ Cb Cσ hbL hσL hb hσ ξ hξa hξ2
  have hstate := hfamily.2.1
  have hnoise := hfamily.2.2.1
  have hinc := picard_ae_eventually_uniform_increments hB.toIsPreBrownianReal ℱ hBa hind
    b σ Lb Lσ Cb Cσ hbL hσL hb hσ ξ X I (fun n => (hstate n).1)
    (fun n => (hstate n).2.1) (fun n => (hstate n).2.2.1)
    (fun n => (hnoise n).2.1) (fun n => (hnoise n).2.2.1)
    (fun n => (hnoise n).2.2.2.1) (fun n => (hnoise n).2.2.2.2.1)
    hfamily.2.2.2.1 T A (by dsimp only [A]; positivity) hgeo
  have hpath := picardContinuousLimit_common_paths X T (fun n => (hstate n).2.1) hinc
  have hms := picardContinuousLimit_mean_square ℱ X T (fun n => (hstate n).1)
    (fun n => (hstate n).2.2.1) (hpath.mono fun _ h => h.2) A
    (by dsimp only [A]; positivity) hgeo
  refine ⟨X, I, ⟨hfamily, hgeo, hfixed⟩,
    picardContinuousLimit_stronglyAdapted ℱ X T (fun n => (hstate n).1), hpath, ?_, hms⟩
  filter_upwards [hpath, ae_all_iff.mpr (fun n => (hstate n).2.2.2)] with ω hp hi
  have hc : Tendsto (fun n => X n (min 0 T) ω) atTop (𝓝 (ξ ω)) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      rw [min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le)]
      exact (hi n).symm
  have hl := hp.2 0
  exact tendsto_nhds_unique hl hc

end LaguerreGeneral.Internal
