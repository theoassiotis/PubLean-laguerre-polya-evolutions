module

public import LaguerreEvolution.Internal.VectorPicardContinuousLimit
public import LaguerreEvolution.Internal.VectorPicardMeanSquare
import Mathlib.Tactic

/-! From initial data: one common original-filtration continuous adapted
coupled vector Picard limit with the entire previous family and L² rates.
Passing its own vector SDE equation remains a subsequent obligation. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_lipschitz_vector_picard_continuous_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
      ((X 0 = (fun _ => ξ) ∧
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
          ∀ k, (∫ ω, (X k t ω i - Z ω i) ^ 2 ∂P) ≤ 4 * A * (1 / 4 : ℝ) ^ k) ∧
      StronglyAdapted ℱ (vectorPicardContinuousLimit X T) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => vectorPicardContinuousLimit X T t ω) ∧
        ∀ t, Tendsto (fun k => X k (min t T) ω) atTop (𝓝 (vectorPicardContinuousLimit X T t ω))) ∧
      (vectorPicardContinuousLimit X T 0 =ᵐ[P] ξ) ∧
      ∀ i t, MemLp (fun ω => vectorPicardContinuousLimit X T t ω i) 2 P ∧
        Tendsto (fun k => ∫ ω, (X k (min t T) ω i - vectorPicardContinuousLimit X T t ω i) ^ 2 ∂P) atTop (𝓝 0) ∧
        ∀ k, (∫ ω, (X k (min t T) ω i - vectorPicardContinuousLimit X T t ω i) ^ 2 ∂P) ≤
          4 * A * (1 / 4 : ℝ) ^ k := by
  dsimp only
  let T := vectorPicardContractionHorizon n Lb Lσ
  let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
  obtain ⟨X, I, hfamily, hgeo, hfixed⟩ := exists_bounded_lipschitz_vector_picard_mean_square_limit
    n B hB ℱ hBa hind b σ Lb Lσ hbL hσL Cb Cσ hb hσ ξ hξa hξ2
  have hstate := hfamily.2.1
  have hnoise := hfamily.2.2.1
  have hinc (i : Fin n) := vector_picard_coordinate_uniform_increments (hB i).toIsPreBrownianReal
    ℱ (hBa i) (hind i) n (fun z => b z i) (fun z => σ z i) Lb Lσ Cb Cσ
    (hbL i) (hσL i) (fun z => hb z i) (fun z => hσ z i) i (fun ω => ξ ω i) X
    (fun k t ω => I k t ω i) (fun k => (hstate k).1) (fun k => (hstate k).2.1)
    (fun k => (hstate k).2.2.1) (fun k => ((hnoise k).2.2 i).1)
    (fun k => ((hnoise k).2.1).mono fun _ h => (continuous_apply i).comp h)
    (fun k => ((hnoise k).2.2 i).2.1) (fun k => ((hnoise k).2.2 i).2.2.1)
    (hfamily.2.2.2.1.mono fun _ h k t => h k t i) T A (by dsimp only [A]; positivity) hgeo
  have hpath := vectorPicardContinuousLimit_common_paths n X T (fun k => (hstate k).2.1) hinc
  have hms := vectorPicardContinuousLimit_mean_square ℱ n X T (fun k => (hstate k).1)
    (fun k => (hstate k).2.2.1) (hpath.mono fun _ h => h.2) A (by dsimp only [A]; positivity) hgeo
  refine ⟨X, I, ⟨hfamily, hgeo, hfixed⟩,
    vectorPicardContinuousLimit_stronglyAdapted ℱ n X T (fun k => (hstate k).1), hpath, ?_, hms⟩
  filter_upwards [hpath, ae_all_iff.mpr (fun k => (hstate k).2.2.2)] with ω hp hi
  have hc : Tendsto (fun k => X k (min 0 T) ω) atTop (𝓝 (ξ ω)) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun k => by
      rw [min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le)]
      exact (hi k).symm
  exact tendsto_nhds_unique (hp.2 0) hc

end LaguerreGeneral.Internal
