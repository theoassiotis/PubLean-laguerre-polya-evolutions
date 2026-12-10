module

public import LaguerreEvolution.Internal.LaguerreDriftRegularity
public import LaguerreEvolution.Internal.LaguerreNoiseRegularization
public import LaguerreEvolution.Internal.BoundedLipschitzVectorNonnegativeSDE
import Mathlib.Tactic

/-! Actual global nonnegative solutions of the spatial/gap/noise regularized
Laguerre source SDE. Every coefficient hypothesis is proved internally, and
the full original-driver integral, martingale and uniqueness contract remains. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

lemma exists_regularized_laguerre_nonnegative_sde_with_pathwise_uniqueness
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (d θ R δ ε : ℝ) (hd : 0 ≤ d) (hθ : 0 ≤ θ) (hR : 0 ≤ R)
    (hδ : 0 < δ) (hε : 0 < ε)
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
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => laguerreNoiseRegularization R ε (Y t ω i)) S ∧
            (fun ω => J S ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (∀ S, (∫ ω, J S ω i ∂P) = 0) ∧
        ∀ S, (∫ ω, J S ω i ^ 2 ∂P) ≤ (2 * Real.sqrt R) ^ 2 * S) ∧
      (∀ᵐ ω ∂P, ∀ S, ∀ i, Y S ω i = ξ ω i +
        (∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i) + J S ω i) ∧
      (∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => laguerreNoiseRegularization R ε (Y t ω i)) S ∧
          (fun ω => Y S ω i - Y 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i) =ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      ∀ i S, (∫ ω, (Y S ω i - ξ ω i) ^ 2 ∂P) ≤
        2 * (2 * |θ| * (|d| / 2 + 2 * n * R ^ 2 / δ ^ 2)) ^ 2 * (S : ℝ) ^ 2 + 2 * (2 * Real.sqrt R) ^ 2 * S) ∧
      ∀ Z : ℝ≥0 → Ω → Fin n → ℝ, StronglyAdapted ℱ Z →
        (∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) → (∀ i t, MemLp (fun ω => Z t ω i) 2 P) →
        (Z 0 =ᵐ[P] ξ) →
        (∀ i S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => laguerreNoiseRegularization R ε (Z t ω i)) S ∧
            (fun ω => Z S ω i - Z 0 ω i - ∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreDriftRegularization n d θ R δ (Z r.toNNReal ω) i) =ᵐ[P]
              itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) →
        ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω) ∧
      (∀ᵐ ω ∂P, ∀ T i, 0 ≤ Y T ω i) := by
  let Lb := Real.toNNReal (2 * |θ| * n * (6 * R / δ ^ 2 + 8 * R ^ 3 / δ ^ 4))
  let Lσ := Real.toNNReal (1 / Real.sqrt ε)
  let Cb := Real.toNNReal (2 * |θ| * (|d| / 2 + 2 * n * R ^ 2 / δ ^ 2))
  let Cσ := Real.toNNReal (2 * Real.sqrt R)
  have hCb : (Cb : ℝ) = 2 * |θ| * (|d| / 2 + 2 * n * R ^ 2 / δ ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  have hCσ : (Cσ : ℝ) = 2 * Real.sqrt R := Real.coe_toNNReal _ (by positivity)
  have hbL (i : Fin n) : LipschitzWith Lb (fun z => laguerreDriftRegularization n d θ R δ z i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (dist_le_pi_dist _ _ i).trans
      ((laguerreDriftRegularization_lipschitz n d θ R δ hR hδ).dist_le_mul x y)
  have hσL (i : Fin n) : LipschitzWith Lσ (fun z : Fin n → ℝ => laguerreNoiseRegularization R ε (z i)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact ((laguerreNoiseRegularization_lipschitz R ε hε).dist_le_mul (x i) (y i)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) Lσ.coe_nonneg)
  obtain ⟨Y,J,hs,hnonneg⟩ := exists_bounded_lipschitz_vector_nonnegative_sde_with_pathwise_uniqueness
    n B hB ℱ hBa hind (laguerreDriftRegularization n d θ R δ)
    (fun z i => laguerreNoiseRegularization R ε (z i)) Lb Lσ hbL hσL Cb Cσ
    (fun z i => by rw [hCb]; exact laguerreDriftRegularization_bound n d θ R δ hR hδ z i)
    (fun z i => by rw [hCσ]; exact laguerreNoiseRegularization_bound R ε hR hε.le (z i))
    (fun z i hi => by rw [laguerreDriftRegularization_lower_exterior n d θ R δ z i hi]; positivity)
    (fun z i hi => laguerreNoiseRegularization_zero_nonpos R ε (z i) hi)
    ξ hξa hξ2 hξnonneg
  refine ⟨Y,J,?_,hnonneg⟩
  simpa only [hCb,hCσ] using hs

end LaguerreGeneral.Internal
