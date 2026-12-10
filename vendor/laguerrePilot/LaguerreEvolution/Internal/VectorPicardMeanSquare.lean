module

public import LaguerreEvolution.Internal.VectorPicardContraction
public import LaguerreEvolution.Internal.MeanSquareGeometricLimit
import Mathlib.Tactic

/-! Actual whole coupled Picard family with geometric coordinate errors and
original-filtration measurable fixed-time vector L² limits. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_lipschitz_vector_picard_mean_square_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (b σ : (Fin n → ℝ) → Fin n → ℝ) (Lb Lσ : ℝ≥0)
    (hbL : ∀ i, LipschitzWith Lb (fun z => b z i)) (hσL : ∀ i, LipschitzWith Lσ (fun z => σ z i))
    (Cb Cσ : ℝ≥0) (hb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ)) (hσ : ∀ z i, ‖σ z i‖ ≤ (Cσ : ℝ))
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ2 : ∀ i, MemLp (fun ω => ξ ω i) 2 P) :
    let T := vectorPicardContractionHorizon n Lb Lσ
    let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
    ∃ X I : ℕ → ℝ≥0 → Ω → Fin n → ℝ,
      (X 0 = (fun _ => ξ) ∧
      (∀ k, StronglyAdapted ℱ (X k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => X k t ω)) ∧
        (∀ i t, MemLp (fun ω => X k t ω i) 2 P) ∧ (X k 0 =ᵐ[P] ξ)) ∧
      (∀ k, StronglyAdapted ℱ (I k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => I k t ω)) ∧
        ∀ i, Martingale (fun t ω => I k t ω i) ℱ P ∧
          (∀ t, MemLp (fun ω => I k t ω i) 2 P) ∧
          (∀ T, ∃ H : predictableL2Closure ℱ P,
            (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X k t ω) i) T ∧
              (fun ω => I k T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
          (∀ T, (∫ ω, I k T ω i ∂P) = 0) ∧
          ∀ T, (∫ ω, I k T ω i ^ 2 ∂P) ≤ (Cσ : ℝ) ^ 2 * T) ∧
      (∀ᵐ ω ∂P, ∀ k T i, X (k + 1) T ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) + I k T ω i) ∧
      (∀ k i T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (X k t ω) i) T ∧
          (fun ω => X (k + 1) T ω i - X (k + 1) 0 ω i -
            ∫ r in Ioc (0 : ℝ) (T : ℝ), b (X k r.toNNReal ω) i) =ᵐ[P]
              itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      ∀ k i T, (∫ ω, (X (k + 1) T ω i - ξ ω i) ^ 2 ∂P) ≤
        2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T) ∧
      (∀ k i t, t ≤ T → (∫ ω, (X (k + 1) t ω i - X k t ω i) ^ 2 ∂P) ≤ A * (1 / 4 : ℝ) ^ k) ∧
      ∀ t, t ≤ T → ∃ Z : Ω → Fin n → ℝ, StronglyMeasurable[ℱ t] Z ∧
        ∀ i, MemLp (fun ω => Z ω i) 2 P ∧
          Tendsto (fun k => ∫ ω, (X k t ω i - Z ω i) ^ 2 ∂P) atTop (𝓝 0) ∧
          ∀ k, (∫ ω, (X k t ω i - Z ω i) ^ 2 ∂P) ≤ 4 * A * (1 / 4 : ℝ) ^ k := by
  dsimp only
  let T := vectorPicardContractionHorizon n Lb Lσ
  let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
  obtain ⟨X, I, hX0, hstate, hnoise, hrec, hraw, hcap⟩ := exists_bounded_vector_picard_sequence
    n B hB ℱ hBa hind b σ (continuous_pi fun i => (hbL i).continuous)
      (continuous_pi fun i => (hσL i).continuous) Cb Cσ hb hσ ξ hξa hξ2
  have hgeo := vector_picard_geometric_difference_bound n B (fun i => (hB i).toIsPreBrownianReal)
    ℱ hBa hind b σ Lb Lσ Cb Cσ hbL hσL hb hσ ξ X I hX0 (fun k => (hstate k).1)
    (fun k => (hstate k).2.1) (fun k => (hstate k).2.2.1)
    (fun k i => ((hnoise k).2.2 i).2.2.1) hrec hcap T (vectorPicardContractionHorizon_small n Lb Lσ).2
  refine ⟨X, I, ⟨hX0, hstate, hnoise, hrec, hraw, hcap⟩, hgeo, ?_⟩
  intro t ht
  have hex (i : Fin n) := mean_square_geometric_limit_stronglyMeasurable (ℱ t)
    (fun k ω => X k t ω i) (fun k => (continuous_apply i).comp_stronglyMeasurable ((hstate k).1 t))
    (fun k => (hstate k).2.2.1 i t) A (by dsimp only [A]; positivity) (fun k => hgeo k i t ht)
  choose Z hZa hZ2 hlim hbound using hex
  let W := fun ω i => Z i ω
  have hWa : StronglyMeasurable[ℱ t] W := by
    let : MeasurableSpace Ω := ℱ t
    have hm : Measurable[ℱ t] W := Measurable.of_eval fun i => (hZa i).measurable
    exact hm.stronglyMeasurable
  exact ⟨W, hWa, fun i => ⟨hZ2 i, hlim i, hbound i⟩⟩

end LaguerreGeneral.Internal
