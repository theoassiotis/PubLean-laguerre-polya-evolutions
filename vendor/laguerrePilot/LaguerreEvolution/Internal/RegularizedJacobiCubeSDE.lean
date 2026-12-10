module

public import LaguerreEvolution.Internal.JacobiDriftRegularization
public import LaguerreEvolution.Internal.JacobiNoiseRegularization
public import LaguerreEvolution.Internal.BoundedLipschitzVectorCubeSDE
import Mathlib.Tactic

/-! Actual global cube SDEs for the literal regularized Jacobi coefficients.
Coefficient conditions are proved internally; no solution or moment input gate. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

lemma exists_regularized_jacobi_cube_sde_with_pathwise_uniqueness
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (a b θ δ ε : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hδ : 0 < δ) (hε : 0 < ε)
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξcube : ∀ᵐ ω ∂P, ξ ω ∈ Icc (0 : Fin n → ℝ) 1) :
    ∃ Y J : ℝ≥0 → Ω → Fin n → ℝ,
      ((StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      (∀ i t, MemLp (fun ω => Y t ω i) 2 P) ∧ (Y 0 =ᵐ[P] ξ) ∧
      StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      (∀ i, Martingale (fun t ω => J t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => J t ω i) 2 P) ∧
        (∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => jacobiNoiseRegularization ε (Y t ω i)) S ∧
            (fun ω => J S ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (∀ S, (∫ ω, J S ω i ∂P) = 0) ∧
        ∀ S, (∫ ω, J S ω i ^ 2 ∂P) ≤ S) ∧
      (∀ᵐ ω ∂P, ∀ S, ∀ i, Y S ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiDriftRegularization n a b θ δ (Y r.toNNReal ω) i) + J S ω i) ∧
      (∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => jacobiNoiseRegularization ε (Y t ω i)) S ∧
          (fun ω => Y S ω i - Y 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiDriftRegularization n a b θ δ (Y r.toNNReal ω) i) =ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      ∀ i S, (∫ ω, (Y S ω i - ξ ω i) ^ 2 ∂P) ≤
        2 * (2 * |θ| * (|a| + |a + b| + 2 * n / δ ^ 2)) ^ 2 * (S : ℝ) ^ 2 + 2 * S) ∧
      ∀ Z : ℝ≥0 → Ω → Fin n → ℝ, StronglyAdapted ℱ Z →
        (∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) → (∀ i t, MemLp (fun ω => Z t ω i) 2 P) →
        (Z 0 =ᵐ[P] ξ) →
        (∀ i S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => jacobiNoiseRegularization ε (Z t ω i)) S ∧
            (fun ω => Z S ω i - Z 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiDriftRegularization n a b θ δ (Z r.toNNReal ω) i) =ᵐ[P]
              itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) →
        ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω) ∧
      (∀ᵐ ω ∂P, ∀ T, Y T ω ∈ Icc (0 : Fin n → ℝ) 1) := by
  let Lb := Real.toNNReal (2 * |θ| * (|a + b| + n * (6 / δ ^ 2 + 8 / δ ^ 4)))
  let Lσ := Real.toNNReal (1 / Real.sqrt ε)
  let Cb := Real.toNNReal (2 * |θ| * (|a| + |a + b| + 2 * n / δ ^ 2))
  have hCb : (Cb : ℝ) = 2 * |θ| * (|a| + |a + b| + 2 * n / δ ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  have hnoise (i : Fin n) : LipschitzWith Lσ
      (fun z : Fin n → ℝ => jacobiNoiseRegularization ε (z i)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact ((jacobiNoiseRegularization_lipschitz ε hε).dist_le_mul (x i) (y i)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) Lσ.coe_nonneg)
  have hdrift (z : Fin n → ℝ) (i : Fin n) :
      ‖jacobiDriftRegularization n a b θ δ z i‖ ≤ (Cb : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact jacobiDriftRegularization_bound n a b θ δ hδ z i
  have hlow (z : Fin n → ℝ) (i : Fin n) (hi : z i ≤ 0) :
      0 ≤ jacobiDriftRegularization n a b θ δ z i := by
    rw [jacobiDriftRegularization_lower_exterior n a b θ δ z i hi]
    positivity
  have hhigh (z : Fin n → ℝ) (i : Fin n) (hi : 1 ≤ z i) :
      jacobiDriftRegularization n a b θ δ z i ≤ 0 := by
    rw [jacobiDriftRegularization_upper_exterior n a b θ δ z i hi]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hθ) hb)
  obtain ⟨Y,J,hs,hcube⟩ := exists_bounded_lipschitz_vector_cube_sde_with_pathwise_uniqueness
    n B hB ℱ hBa hind (jacobiDriftRegularization n a b θ δ)
    (fun z i => jacobiNoiseRegularization ε (z i)) Lb Lσ
    (jacobiDriftRegularization_lipschitz n a b θ δ hδ) hnoise Cb 1 hdrift
    (fun z i => jacobiNoiseRegularization_bound ε hε.le (z i)) hlow hhigh
    (fun z i hi => jacobiNoiseRegularization_zero_outside ε (z i) (Or.inl hi))
    (fun z i hi => jacobiNoiseRegularization_zero_outside ε (z i) (Or.inr hi)) ξ hξa hξcube
  refine ⟨Y,J,?_,hcube⟩
  simpa only [hCb,NNReal.coe_one,one_pow,one_mul,mul_one] using hs

end LaguerreGeneral.Internal
