module

public import LaguerreEvolution.Internal.ScalarHalfLineInvariance
public import LaguerreEvolution.Internal.BoundedLipschitzVectorGlobalWellposedness
import Mathlib.Tactic

/-! Actual nonnegative orthant invariance and bounded Lipschitz vector SDE
construction from original square-integrable nonnegative data. The original
source, noise, residual, moment and universal uniqueness contracts are retained. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma vector_sde_nonnegative_of_inward_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (b σ : (Fin n → ℝ) → Fin n → ℝ)
    (hbcont : ∀ i, Continuous (fun z => b z i))
    (hσcont : ∀ i, Continuous (fun z => σ z i))
    (Cσ : ℝ≥0) (hσ : ∀ z i, ‖σ z i‖ ≤ (Cσ : ℝ))
    (hb0 : ∀ z i, z i ≤ 0 → 0 ≤ b z i)
    (hσ0 : ∀ z i, z i ≤ 0 → σ z i = 0)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hY0 : ∀ᵐ ω ∂P, ∀ i, 0 ≤ Y 0 ω i)
    (hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) i) S ∧
        (fun ω => Y S ω i - Y 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) :
    ∀ᵐ ω ∂P, ∀ T i, 0 ≤ Y T ω i := by
  have hlo (i : Fin n) : ∀ᵐ ω ∂P, ∀ T, 0 ≤ Y T ω i := by
    apply scalar_ito_nonnegative_of_inward_drift (C := Cσ) (hB i) ℱ (hBa i) (hind i)
      (fun t ω => Y t ω i) (fun t ω => b (Y t ω) i) (fun t ω => σ (Y t ω) i)
    · exact fun t => (continuous_apply i).comp_stronglyMeasurable (hYa t)
    · exact hYc.mono fun _ h => (continuous_apply i).comp h
    · filter_upwards [hYc] with ω hω s t
      exact (((hbcont i).comp hω).comp continuous_real_toNNReal).intervalIntegrable s t
    · exact fun t => (hσcont i).comp_stronglyMeasurable (hYa t)
    · exact hYc.mono fun _ h => (hσcont i).comp h
    · exact Eventually.of_forall fun ω t => hσ (Y t ω) i
    · exact hYI i
    · exact hY0.mono fun _ h => h i
    · exact Eventually.of_forall fun ω t ht => hb0 (Y t ω) i ht
    · exact Eventually.of_forall fun ω t ht => hσ0 (Y t ω) i ht
  filter_upwards [ae_all_iff.mpr hlo] with ω hω T i
  exact hω i T

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_lipschitz_vector_nonnegative_sde_with_pathwise_uniqueness {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (b σ : (Fin n → ℝ) → Fin n → ℝ) (Lb Lσ : ℝ≥0)
    (hbL : ∀ i, LipschitzWith Lb (fun z => b z i)) (hσL : ∀ i, LipschitzWith Lσ (fun z => σ z i))
    (Cb Cσ : ℝ≥0) (hb : ∀ z i, ‖b z i‖ ≤ (Cb : ℝ)) (hσ : ∀ z i, ‖σ z i‖ ≤ (Cσ : ℝ))
    (hb0 : ∀ z i, z i ≤ 0 → 0 ≤ b z i)
    (hσ0 : ∀ z i, z i ≤ 0 → σ z i = 0)
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξ2 : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (hξnonneg : ∀ᵐ ω ∂P, ∀ i, 0 ≤ ξ ω i) :
    ∃ Y J : ℝ≥0 → Ω → Fin n → ℝ,
      ((StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      (∀ i t, MemLp (fun ω => Y t ω i) 2 P) ∧ (Y 0 =ᵐ[P] ξ) ∧
      StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      (∀ i, Martingale (fun t ω => J t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => J t ω i) 2 P) ∧
        (∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) i) S ∧
            (fun ω => J S ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (∀ S, (∫ ω, J S ω i ∂P) = 0) ∧
        ∀ S, (∫ ω, J S ω i ^ 2 ∂P) ≤ (Cσ : ℝ) ^ 2 * S) ∧
      (∀ᵐ ω ∂P, ∀ S, ∀ i, Y S ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω) i) + J S ω i) ∧
      (∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) i) S ∧
          (fun ω => Y S ω i - Y 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω) i) =ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      ∀ i S, (∫ ω, (Y S ω i - ξ ω i) ^ 2 ∂P) ≤
        2 * (Cb : ℝ) ^ 2 * (S : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * S) ∧
      ∀ Z : ℝ≥0 → Ω → Fin n → ℝ, StronglyAdapted ℱ Z →
        (∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) → (∀ i t, MemLp (fun ω => Z t ω i) 2 P) →
        (Z 0 =ᵐ[P] ξ) →
        (∀ i S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Z t ω) i) S ∧
            (fun ω => Z S ω i - Z 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (Z r.toNNReal ω) i) =ᵐ[P]
              itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) →
        ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω) ∧
      (∀ᵐ ω ∂P, ∀ T i, 0 ≤ Y T ω i) := by
  obtain ⟨Y, J, hsol, hu⟩ := exists_bounded_lipschitz_vector_global_sde_with_pathwise_uniqueness
    n B hB ℱ hBa hind b σ Lb Lσ hbL hσL Cb Cσ hb hσ ξ hξa hξ2
  have hold := hsol
  rcases hsol with ⟨hYa, hYc, _hY2, hY0, _hJa, _hJc, _hJcoord, _hrec, hYI, _hcap⟩
  refine ⟨Y, J, ⟨hold, hu⟩, ?_⟩
  apply vector_sde_nonnegative_of_inward_drift n B hB ℱ hBa hind b σ
    (fun i => (hbL i).continuous) (fun i => (hσL i).continuous) Cσ hσ hb0 hσ0 Y hYa hYc
  · filter_upwards [hY0, hξnonneg] with ω h₀ hξ i
    have hz := congrFun h₀ i
    change Y 0 ω i = ξ ω i at hz
    rw [hz]
    exact hξ i
  · exact hYI

end LaguerreGeneral.Internal
