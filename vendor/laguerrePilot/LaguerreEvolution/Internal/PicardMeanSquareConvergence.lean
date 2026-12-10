module

public import LaguerreEvolution.Internal.PicardContractionHorizon
public import LaguerreEvolution.Internal.MeanSquareGeometricLimit
import Mathlib.Tactic

/-! Produce bounded Lipschitz Picard sequences with uniform short-horizon
geometric errors and actual L² random-variable limits at every fixed time.
No common continuous limit process or SDE fixed point is asserted here. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_lipschitz_picard_mean_square_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
      (X 0 = (fun _ => ξ) ∧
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
        ∀ n, (∫ ω, (X n t ω - Z ω) ^ 2 ∂P) ≤ 4 * A * (1 / 4 : ℝ) ^ n := by
  dsimp only
  let T := picardContractionHorizon Lb Lσ
  let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
  obtain ⟨X, I, hX0, hstate, hnoise, hrec, hraw, hcap⟩ := exists_bounded_picard_sequence
    hB ℱ hBa hind b σ hbL.continuous hσL.continuous Cb Cσ hb hσ ξ hξa hξ2
  have hgeo := picard_geometric_difference_bound hB.toIsPreBrownianReal ℱ hBa hind b σ Lb Lσ Cb Cσ
    hbL hσL hb hσ ξ X I hX0 (fun n => (hstate n).1) (fun n => (hstate n).2.1)
    (fun n => (hstate n).2.2.1) (fun n => (hnoise n).2.2.2.2.1) hrec hcap T
    (picardContractionHorizon_small Lb Lσ).2
  refine ⟨X, I, ⟨hX0, hstate, hnoise, hrec, hraw, hcap⟩, hgeo, ?_⟩
  intro t ht
  exact mean_square_geometric_limit_stronglyMeasurable (ℱ t) (fun n => X n t)
    (fun n => (hstate n).1 t) (fun n => (hstate n).2.2.1 t) A
    (by dsimp only [A]; positivity) (fun n => hgeo n t ht)

end LaguerreGeneral.Internal
