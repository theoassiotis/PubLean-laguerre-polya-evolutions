module

public import LaguerreEvolution.Internal.JacobiSquareRootCutoffUniqueness
import Mathlib.Tactic

/-! Actual global fixed-cutoff Jacobi square-root SDE wellposedness from original
initial data, retaining the complete existence and own-integral contract. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_jacobi_square_root_cutoff_sde_with_pathwise_uniqueness
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b θ δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hδ : 0 < δ)
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξcube : ∀ᵐ ω ∂P, ξ ω ∈ Icc (0 : Fin n → ℝ) 1) :
    ∃ Y J : ℝ≥0 → Ω → Fin n → ℝ,
      (StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      (∀ i t, MemLp (fun ω => Y t ω i) 2 P) ∧ (Y 0=ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1) ∧
      StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      (∀ i, Martingale (fun t ω => J t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => J t ω i) 2 P) ∧
        (∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
          (fun ω => J S ω i)=ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        ((fun ω => J 0 ω i)=ᵐ[P] fun _ => 0) ∧
        (∀ S, (∫ ω,J S ω i ∂P)=0) ∧
        ∀ S, (∫ ω,J S ω i^2 ∂P) ≤ S) ∧
      (∀ᵐ ω ∂P, ∀ S i, Y S ω i=ξ ω i+
        (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ δ (Y r.toNNReal ω) i)+J S ω i) ∧
      (∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
        (fun ω => Y S ω i-Y 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ δ (Y r.toNNReal ω) i)
          =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ᵐ ω ∂P, ∀ i (S : ℝ≥0), IntegrableOn
        (fun r : ℝ => jacobiDriftRegularization n a b θ δ (Y r.toNNReal ω) i)
        (Ioc (0 : ℝ) (S : ℝ))) ∧
      ∀ i S, (∫ ω,(Y S ω i-ξ ω i)^2 ∂P) ≤
        2*(2 * |θ| * (|a|+|a+b|+2*n/δ^2))^2*(S : ℝ)^2+2*S ) ∧
      ∀ Z : ℝ≥0 → Ω → Fin n → ℝ, StronglyAdapted ℱ Z →
        (∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) → (Z 0=ᵐ[P] ξ) →
        (∀ i S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => jacobiItoDiffusion (Z t ω i)) S ∧
          (fun ω => Z S ω i-Z 0 ω i-
            ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ δ (Z r.toNNReal ω) i)
            =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) →
        ∀ᵐ ω ∂P, ∀ t,Y t ω=Z t ω := by
  obtain ⟨Y,J,hold⟩ := exists_jacobi_square_root_cutoff_sde n B hB ℱ hBa hind
    a b θ δ ha hb hθ hδ ξ hξa hξcube
  have hkeep := hold
  rcases hold with ⟨hYa,hYc,_hY2,hY0,hYcube,_hJa,_hJc,_hcoord,_hrec,hYI,_hdrift,_hcap⟩
  refine ⟨Y,J,hkeep,?_⟩
  intro Z hZa hZc hZ0 hZI
  have hZcube : ∀ᵐ ω ∂P, ∀ t,Z t ω ∈ Icc (0 : Fin n → ℝ) 1 := by
    apply jacobi_square_root_cutoff_cube_invariant n B hB ℱ hBa hind a b θ δ ha hb hθ hδ Z hZa hZc
    · filter_upwards [hZ0,hξcube] with ω hz hc
      simpa only [hz] using hc
    · exact hZI
  exact jacobi_square_root_cutoff_pathwise_unique n B hB ℱ hBa hind a b θ δ hδ
    Y Z hYa hZa hYc hZc hYcube hZcube hYI hZI (hY0.trans hZ0.symm)

end LaguerreGeneral.Internal
