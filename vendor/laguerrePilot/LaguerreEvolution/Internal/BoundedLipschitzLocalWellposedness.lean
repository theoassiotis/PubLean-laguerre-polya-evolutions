module

public import LaguerreEvolution.Internal.BoundedLipschitzLocalUniqueness
import Mathlib.Tactic

/-! The actual initial-data local SDE constructor with its complete original
contract and uniqueness up to common-event path equality on the same horizon. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_lipschitz_local_sde_with_pathwise_uniqueness {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0) (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P) :
    let T := picardContractionHorizon Lb Lσ
    ∃ Y J : ℝ≥0 → Ω → ℝ,
      (StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      (∀ t, MemLp (Y t) 2 P) ∧ (Y 0 =ᵐ[P] ξ) ∧
      StronglyAdapted ℱ J ∧ Martingale J ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧ (∀ t, MemLp (J t) 2 P) ∧
      (∀ S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω)) S ∧
          J S =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
      (∀ S, (∫ ω, J S ω ∂P) = 0) ∧
      (∀ S, (∫ ω, J S ω ^ 2 ∂P) ≤ (Cσ : ℝ) ^ 2 * S) ∧
      (∀ᵐ ω ∂P, ∀ S ≤ T, Y S ω = ξ ω +
        (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω)) + J S ω) ∧
      (∀ S ≤ T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω)) S ∧
          (fun ω => Y S ω - Y 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω)) =ᵐ[P]
            itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) ∧
      ∀ S ≤ T, (∫ ω, (Y S ω - ξ ω) ^ 2 ∂P) ≤
        2 * (Cb : ℝ) ^ 2 * (S : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * S) ∧
      ∀ Z : ℝ≥0 → Ω → ℝ, StronglyAdapted ℱ Z →
        (∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) → (∀ t, MemLp (Z t) 2 P) →
        (Z 0 =ᵐ[P] ξ) →
        (∀ S ≤ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Z t ω)) S ∧
            (fun ω => Z S ω - Z 0 ω - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (Z r.toNNReal ω)) =ᵐ[P]
              itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H) →
        ∀ᵐ ω ∂P, ∀ t ≤ T, Y t ω = Z t ω := by
  dsimp only
  let T := picardContractionHorizon Lb Lσ
  obtain ⟨Y, J, hYa, hYc, hY2, hY0, hJa, hJm, hJc, hJ2, hJH, hJmean, hJenergy, hrec, hYI, hcap⟩ :=
    exists_bounded_lipschitz_local_sde hB ℱ hBa hind b σ Lb Lσ Cb Cσ hbL hσL hb hσ ξ hξa hξ2
  refine ⟨Y, J, ⟨hYa, hYc, hY2, hY0, hJa, hJm, hJc, hJ2, hJH, hJmean, hJenergy, hrec, hYI, hcap⟩, ?_⟩
  intro Z hZa hZc hZ2 hZ0 hZI
  exact bounded_lipschitz_local_pathwise_unique hB.toIsPreBrownianReal ℱ hBa hind b σ Lb Lσ Cb Cσ
    hbL hσL hb hσ Y Z hYa hZa hYc hZc hY2 hZ2 T le_rfl hYI hZI (hY0.trans hZ0.symm)

end LaguerreGeneral.Internal
