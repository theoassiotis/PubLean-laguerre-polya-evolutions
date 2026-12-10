module

public import LaguerreEvolution.Internal.CoupledPicardLimitEquation
import Mathlib.Tactic

/-! Actual coupled vector local SDE existence from original filtered Brownian
family and initial data. Every own integral and common-time equation is produced. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_lipschitz_vector_local_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    ∃ Y J : ℝ≥0 → Ω → Fin n → ℝ,
      StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      (∀ i t, MemLp (fun ω => Y t ω i) 2 P) ∧ (Y 0 =ᵐ[P] ξ) ∧
      StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      (∀ i, Martingale (fun t ω => J t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => J t ω i) 2 P) ∧
        (∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) i) S ∧
            (fun ω => J S ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (∀ S, (∫ ω, J S ω i ∂P) = 0) ∧
        ∀ S, (∫ ω, J S ω i ^ 2 ∂P) ≤ (Cσ : ℝ) ^ 2 * S) ∧
      (∀ᵐ ω ∂P, ∀ S ≤ T, ∀ i, Y S ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω) i) + J S ω i) ∧
      (∀ i S, S ≤ T → ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => σ (Y t ω) i) S ∧
          (fun ω => Y S ω i - Y 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω) i) =ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      ∀ i S, S ≤ T → (∫ ω, (Y S ω i - ξ ω i) ^ 2 ∂P) ≤
        2 * (Cb : ℝ) ^ 2 * (S : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * S := by
  dsimp only
  let T := vectorPicardContractionHorizon n Lb Lσ
  obtain ⟨X, I, hprior, hYa, hYpath, hY0, hYms⟩ := exists_bounded_lipschitz_vector_picard_continuous_limit
    n B hB ℱ hBa hind b σ Lb Lσ hbL hσL Cb Cσ hb hσ ξ hξa hξ2
  let Y := vectorPicardContinuousLimit X T
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := hYpath.mono fun _ h => h.1
  obtain ⟨Z, J, _, _, _, _, hJa, hJc, hJcoord, hZrec, hZcap⟩ := exists_bounded_vector_picard_step
    n B hB ℱ hBa hind b σ (continuous_pi fun i => (hbL i).continuous)
      (continuous_pi fun i => (hσL i).continuous) Cb Cσ hb hσ ξ hξa hξ2 Y hYa hYc
  have heq (i S) (hS : S ≤ T) : (fun ω => Y S ω i) =ᵐ[P] (fun ω => ξ ω i +
      (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω) i) + J S ω i) := by
    obtain ⟨G, hG, hJG⟩ := (hJcoord i).2.2.1 S
    exact coupled_picard_limit_fixed_time_equation (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
      n (fun z => b z i) (fun z => σ z i) (hbL i).continuous (hσL i).continuous Cb Cσ
      (fun z => hb z i) (fun z => hσ z i) i (fun ω => ξ ω i) X (fun k t ω => I k t ω i) Y T S hS
      (fun k => (hprior.1.2.1 k).2.1) (hYpath.mono fun _ h => h.2)
      (hprior.1.2.2.2.1.mono fun _ h k t => h k t i)
      (fun k => ((hprior.1.2.2.1 k).2.2 i).2.2.1 S) (fun ω => J S ω i) G hG hJG
  have hreci (i) := continuous_coupled_local_sde_of_fixed_time n (fun z => b z i) (hbL i).continuous
    i (fun ω => ξ ω i) Y (fun t ω => J t ω i) T hYc
    (hJc.mono fun _ h => (continuous_apply i).comp h) (heq i)
  have hrec : ∀ᵐ ω ∂P, ∀ S ≤ T, ∀ i, Y S ω i = ξ ω i +
      (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω) i) + J S ω i := by
    filter_upwards [ae_all_iff.mpr hreci] with ω hω S hS i
    exact hω i S hS
  refine ⟨Y, J, hYa, hYc, (fun i t => (hYms i t).1), hY0, hJa, hJc, hJcoord, hrec, ?_, ?_⟩
  · intro i S hS
    obtain ⟨H, hH, hJ⟩ := (hJcoord i).2.2.1 S
    refine ⟨H, hH, ?_⟩
    filter_upwards [hrec, hY0, hJ] with ω hr h₀ hj
    have hs := hr S hS i
    have hz := congrFun h₀ i
    change Y S ω i - Y 0 ω i - _ = _
    linarith only [hs, hz, hj]
  · intro i S hS
    have hYZ : (fun ω => Y S ω i) =ᵐ[P] (fun ω => Z S ω i) := by
      filter_upwards [heq i S hS, hZrec] with ω hy hz
      exact hy.trans (hz S i).symm
    calc
      _ = ∫ ω, (Z S ω i - ξ ω i) ^ 2 ∂P := integral_congr_ae (hYZ.mono fun ω h => by
        change (Y S ω i - ξ ω i) ^ 2 = (Z S ω i - ξ ω i) ^ 2
        change Y S ω i = Z S ω i at h
        rw [h])
      _ ≤ _ := hZcap i S

end LaguerreGeneral.Internal
