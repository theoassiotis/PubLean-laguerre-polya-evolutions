module

public import LaguerreEvolution.Internal.PicardLimitEquation
import Mathlib.Tactic

/-! Actual scalar local SDE existence from bounded Lipschitz coefficients,
given filtered Brownian data and an arbitrary original-filtration L² initial
variable. The solution equation holds on one common positive-horizon event. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_bounded_lipschitz_local_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (b σ : ℝ → ℝ) (Lb Lσ Cb Cσ : ℝ≥0) (hbL : LipschitzWith Lb b) (hσL : LipschitzWith Lσ σ)
    (hb : ∀ z, ‖b z‖ ≤ (Cb : ℝ)) (hσ : ∀ z, ‖σ z‖ ≤ (Cσ : ℝ))
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ2 : MemLp ξ 2 P) :
    let T := picardContractionHorizon Lb Lσ
    ∃ Y J : ℝ≥0 → Ω → ℝ,
      StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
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
        2 * (Cb : ℝ) ^ 2 * (S : ℝ) ^ 2 + 2 * (Cσ : ℝ) ^ 2 * S := by
  dsimp only
  let T := picardContractionHorizon Lb Lσ
  obtain ⟨X, I, hprior, hYa, hYpath, hY0, hYms⟩ := exists_bounded_lipschitz_picard_continuous_limit
    hB ℱ hBa hind b σ Lb Lσ Cb Cσ hbL hσL hb hσ ξ hξa hξ2
  let Y := picardContinuousLimit X T
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := hYpath.mono fun _ h => h.1
  obtain ⟨Z, J, _, _, _, _, hJa, hJm, hJc, hJ2, hJH, hJmean, hJenergy, hZrec, hZcap⟩ :=
    exists_bounded_picard_step hB ℱ hBa hind b σ hbL.continuous hσL.continuous Cb Cσ hb hσ
      ξ hξa hξ2 Y hYa hYc
  have heq (S) (hS : S ≤ T) : Y S =ᵐ[P] (fun ω => ξ ω +
      (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω)) + J S ω) := by
    obtain ⟨G, hG, hJG⟩ := hJH S
    exact picard_limit_fixed_time_equation hB.toIsPreBrownianReal ℱ hBa hind b σ
      hbL.continuous hσL.continuous Cb Cσ hb hσ ξ X I Y T S hS
      (fun n => (hprior.1.2.1 n).2.1) (hYpath.mono fun _ h => h.2)
      hprior.1.2.2.2.1 (fun n => (hprior.1.2.2.1 n).2.2.2.2.1 S) (J S) G hG hJG
  have hrec := continuous_local_sde_of_fixed_time b hbL.continuous ξ Y J T hYc hJc heq
  refine ⟨Y, J, hYa, hYc, (fun t => (hYms t).1), hY0, hJa, hJm, hJc, hJ2,
    hJH, hJmean, hJenergy, hrec, ?_, ?_⟩
  · intro S hS
    obtain ⟨H, hH, hJ⟩ := hJH S
    refine ⟨H, hH, ?_⟩
    filter_upwards [hrec, hY0, hJ] with ω hr h₀ hj
    have hs := hr S hS
    change Y S ω - Y 0 ω - _ = _
    linarith only [hs, h₀, hj]
  · intro S hS
    have hYZ : Y S =ᵐ[P] Z S := by
      filter_upwards [heq S hS, hZrec] with ω hy hz
      exact hy.trans (hz S).symm
    calc
      _ = ∫ ω, (Z S ω - ξ ω) ^ 2 ∂P := integral_congr_ae (hYZ.mono fun ω h => by rw [h])
      _ ≤ _ := hZcap S

end LaguerreGeneral.Internal
