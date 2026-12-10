module

public import LaguerreEvolution.Internal.VectorPicardGlobalLimit
import Mathlib.Tactic

/-! From original driver/initial data, produce a literal unfrozen global
continuous adapted vector Picard limit on the SAME all-horizon family. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_lipschitz_vector_picard_global_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
        2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T ) ∧
      ∀ T : ℝ≥0,
        let ρ := picardExponentialRate n Lb Lσ T
        let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
        (∀ k i t, t ≤ T → (∫ ω, (X (k + 1) t ω i - X k t ω i) ^ 2 ∂P) ≤
          A * Real.exp (ρ * t) * (1 / 4 : ℝ) ^ k) ∧
        ∀ k i t, t ≤ T → (∫ ω, (X (k + 1) t ω i - X k t ω i) ^ 2 ∂P) ≤
          (A * Real.exp (ρ * T)) * (1 / 4 : ℝ) ^ k ) ∧
      StronglyAdapted ℱ (vectorPicardGlobalLimit X) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => vectorPicardGlobalLimit X t ω) ∧
        ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (vectorPicardGlobalLimit X t ω))) ∧
      (vectorPicardGlobalLimit X 0 =ᵐ[P] ξ) ∧
      ∀ T : ℝ≥0,
        let ρ := picardExponentialRate n Lb Lσ T
        let A := 2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T
        ∀ i t, t ≤ T → MemLp (fun ω => vectorPicardGlobalLimit X t ω i) 2 P ∧
          Tendsto (fun k => ∫ ω, (X k t ω i - vectorPicardGlobalLimit X t ω i) ^ 2 ∂P) atTop (𝓝 0) ∧
          ∀ k, (∫ ω, (X k t ω i - vectorPicardGlobalLimit X t ω i) ^ 2 ∂P) ≤
            4 * (A * Real.exp (ρ * T)) * (1 / 4 : ℝ) ^ k := by
  obtain ⟨X, I, hfamily, hprofiles⟩ := exists_bounded_lipschitz_vector_picard_all_finite_horizons
    n B hB ℱ hBa hind b σ Lb Lσ hbL hσL Cb Cσ hb hσ ξ hξa hξ2
  let C := fun T : ℝ≥0 => (2 * (Cb : ℝ) ^ 2 * (T : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * T) *
    Real.exp (picardExponentialRate n Lb Lσ T * T)
  have hC (T) : 0 ≤ C T := by dsimp only [C]; positivity
  have hgeo : ∀ T k i t, t ≤ T → (∫ ω, (X (k + 1) t ω i - X k t ω i) ^ 2 ∂P) ≤ C T * (1 / 4 : ℝ) ^ k :=
    fun T => (hprofiles T).2
  have hstate := hfamily.2.1
  have hnoise := hfamily.2.2.1
  have hinc (m : ℕ) (i : Fin n) := vector_picard_coordinate_uniform_increments (hB i).toIsPreBrownianReal
    ℱ (hBa i) (hind i) n (fun z => b z i) (fun z => σ z i) Lb Lσ Cb Cσ
    (hbL i) (hσL i) (fun z => hb z i) (fun z => hσ z i) i (fun ω => ξ ω i) X
    (fun k t ω => I k t ω i) (fun k => (hstate k).1) (fun k => (hstate k).2.1)
    (fun k => (hstate k).2.2.1) (fun k => ((hnoise k).2.2 i).1)
    (fun k => ((hnoise k).2.1).mono fun _ h => (continuous_apply i).comp h)
    (fun k => ((hnoise k).2.2 i).2.1) (fun k => ((hnoise k).2.2 i).2.2.1)
    (hfamily.2.2.2.1.mono fun _ h k t => h k t i) (m : ℝ≥0) (C m) (hC m) (hgeo m)
  have hpath := vectorPicardGlobalLimit_common_paths n X (fun k => (hstate k).2.1) hinc
  have hms := vectorPicardGlobalLimit_mean_square ℱ n X (fun k => (hstate k).1)
    (fun k => (hstate k).2.2.1) (hpath.mono fun _ h => h.2) C hC hgeo
  exact ⟨X, I, ⟨hfamily, hprofiles⟩,
    vectorPicardGlobalLimit_stronglyAdapted ℱ n X (fun k => (hstate k).1), hpath,
    vectorPicardGlobalLimit_initial n X ξ (fun k => (hstate k).2.2.2) (hpath.mono fun _ h => h.2), hms⟩

end LaguerreGeneral.Internal
