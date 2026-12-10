module

public import LaguerreEvolution.Internal.JacobiGapExitCompatibility
public import LaguerreEvolution.Internal.JacobiSquareRootCutoffWellposedness
import Mathlib.Tactic

/-! Actual compatible-cutoff Jacobi square-root SDEs from original data,
retaining BOTH entire global existence and pathwise-uniqueness contracts. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma exists_compatible_jacobi_square_root_cutoff_sdes
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b θ δ ε η : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hδ : 0 < δ) (hε : 0 < ε) (hδη : δ ≤ η) (hεη : ε ≤ η)
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξcube : ∀ᵐ ω ∂P, ξ ω ∈ Icc (0 : Fin n → ℝ) 1) :
    ∃ X J Y K : ℝ≥0 → Ω → Fin n → ℝ,
      ((StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ i t, MemLp (fun ω => X t ω i) 2 P) ∧ (X 0=ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1) ∧
      StronglyAdapted ℱ J ∧ (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      (∀ i, Martingale (fun t ω => J t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => J t ω i) 2 P) ∧
        (∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
          (fun ω => J S ω i)=ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        ((fun ω => J 0 ω i)=ᵐ[P] fun _ => 0) ∧
        (∀ S, (∫ ω,J S ω i ∂P)=0) ∧
        ∀ S, (∫ ω,J S ω i^2 ∂P) ≤ S) ∧
      (∀ᵐ ω ∂P, ∀ S i, X S ω i=ξ ω i+
        (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ δ (X r.toNNReal ω) i)+J S ω i) ∧
      (∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
        (fun ω => X S ω i-X 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ δ (X r.toNNReal ω) i)
          =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ᵐ ω ∂P, ∀ i (S : ℝ≥0), IntegrableOn
        (fun r : ℝ => jacobiDriftRegularization n a b θ δ (X r.toNNReal ω) i)
        (Ioc (0 : ℝ) (S : ℝ))) ∧
      ∀ i S, (∫ ω,(X S ω i-ξ ω i)^2 ∂P) ≤
        2*(2 * |θ| * (|a|+|a+b|+2*n/δ^2))^2*(S : ℝ)^2+2*S ) ∧
      ∀ Z : ℝ≥0 → Ω → Fin n → ℝ, StronglyAdapted ℱ Z →
        (∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) → (Z 0=ᵐ[P] ξ) →
        (∀ i S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => jacobiItoDiffusion (Z t ω i)) S ∧
          (fun ω => Z S ω i-Z 0 ω i-
            ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ δ (Z r.toNNReal ω) i)
            =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) →
        ∀ᵐ ω ∂P, ∀ t,X t ω=Z t ω) ∧
      ((StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      (∀ i t, MemLp (fun ω => Y t ω i) 2 P) ∧ (Y 0=ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1) ∧
      StronglyAdapted ℱ K ∧ (∀ᵐ ω ∂P, Continuous (fun t => K t ω)) ∧
      (∀ i, Martingale (fun t ω => K t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => K t ω i) 2 P) ∧
        (∀ S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
          (fun ω => K S ω i)=ᵐ[P]
            itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        ((fun ω => K 0 ω i)=ᵐ[P] fun _ => 0) ∧
        (∀ S, (∫ ω,K S ω i ∂P)=0) ∧
        ∀ S, (∫ ω,K S ω i^2 ∂P) ≤ S) ∧
      (∀ᵐ ω ∂P, ∀ S i, Y S ω i=ξ ω i+
        (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ ε (Y r.toNNReal ω) i)+K S ω i) ∧
      (∀ i S, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
        (fun ω => Y S ω i-Y 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ ε (Y r.toNNReal ω) i)
          =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ᵐ ω ∂P, ∀ i (S : ℝ≥0), IntegrableOn
        (fun r : ℝ => jacobiDriftRegularization n a b θ ε (Y r.toNNReal ω) i)
        (Ioc (0 : ℝ) (S : ℝ))) ∧
      ∀ i S, (∫ ω,(Y S ω i-ξ ω i)^2 ∂P) ≤
        2*(2 * |θ| * (|a|+|a+b|+2*n/ε^2))^2*(S : ℝ)^2+2*S ) ∧
      ∀ Z : ℝ≥0 → Ω → Fin n → ℝ, StronglyAdapted ℱ Z →
        (∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) → (Z 0=ᵐ[P] ξ) →
        (∀ i S, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => jacobiItoDiffusion (Z t ω i)) S ∧
          (fun ω => Z S ω i-Z 0 ω i-
            ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization n a b θ ε (Z r.toNNReal ω) i)
            =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) →
        ∀ᵐ ω ∂P, ∀ t,Y t ω=Z t ω) ∧
      let f := fun t ω => min (jacobiGapSensor n η (X t ω)) (jacobiGapSensor n η (Y t ω))
      ∀ᵐ ω ∂P,∀ T t,X (min t (boundedClosedExitTime f T ω)) ω=Y (min t (boundedClosedExitTime f T ω)) ω := by
  obtain ⟨X,J,hX,hXu⟩ := exists_jacobi_square_root_cutoff_sde_with_pathwise_uniqueness
    n B hB ℱ hBa hind a b θ δ ha hb hθ hδ ξ hξa hξcube
  obtain ⟨Y,K,hY,hYu⟩ := exists_jacobi_square_root_cutoff_sde_with_pathwise_uniqueness
    n B hB ℱ hBa hind a b θ ε ha hb hθ hε ξ hξa hξcube
  have hXkeep := And.intro hX hXu
  have hYkeep := And.intro hY hYu
  rcases hX with ⟨hXa,hXc,_hX2,hX0,hXcube,_hJa,_hJc,_hJcoord,_hXrec,hXI,_hXd,_hXcap⟩
  rcases hY with ⟨hYa,hYc,_hY2,hY0,hYcube,_hKa,_hKc,_hKcoord,_hYrec,hYI,_hYd,_hYcap⟩
  refine ⟨X,J,Y,K,hXkeep,hYkeep,?_⟩
  exact jacobi_cutoff_common_gap_exit_pathwise_unique n B hB ℱ hBa hind a b θ δ ε η
    hδ hε hδη hεη X Y hXa hYa hXc hYc hXcube hYcube hXI hYI (hX0.trans hY0.symm)


end LaguerreGeneral.Internal
