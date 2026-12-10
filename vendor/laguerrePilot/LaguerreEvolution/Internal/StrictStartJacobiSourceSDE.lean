module

public import LaguerreEvolution.Internal.JacobiStrictStartGluing
import Mathlib.Tactic

/-! Original-data strong construction for uniformly separated ordered starts.
The actual source singular equation is produced, not a construction premise. -/

public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
theorem exists_jacobi_uniformly_separated_source_sde
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (a b θ κ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (ξ : Ω → Fin n → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ)
    (hξcube : ∀ᵐ ω ∂P, ξ ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hξgap : ∀ᵐ ω ∂P,∀ i j,i ≠ j → κ ≤ |ξ ω i-ξ ω j|)
    (hξo : ∀ᵐ ω ∂P,StrictMono (ξ ω)) :
    ∃ Y W : ℝ≥0 → Ω → Fin n → ℝ,
      StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P,Continuous (fun t => Y t ω)) ∧ (Y 0=ᵐ[P] ξ) ∧
      (∀ᵐ ω ∂P,∀ t,Y t ω ∈ Icc (0 : Fin n → ℝ) 1 ∧ StrictMono (Y t ω)) ∧
      StronglyAdapted ℱ W ∧ (∀ᵐ ω ∂P,Continuous (fun t => W t ω)) ∧
      (∀ i,Martingale (fun t ω => W t ω i) ℱ P ∧ (∀ t,MemLp (fun ω => W t ω i) 2 P) ∧
        ∀ S,∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
            horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
          (fun ω => W S ω i)=ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ i,∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
        (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P,∀ S i,Y S ω i=ξ ω i+
        (∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (Y r.toNNReal ω) i)+W S ω i) ∧
      (∀ i S,∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
          horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
        (fun ω => Y S ω i-Y 0 ω i-
          ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiItoDrift n a b θ (Y r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) := by
  obtain ⟨X,J,hsol,_hprob,_hcompat,hgood,hevent⟩ := exists_jacobi_collision_cutoff_family
    n B hB ℱ hBa hind hcross hjoint a b θ κ ha hb hθ hκ hκ1 ξ hξa hξcube hξgap
  have hs (k) := (hsol k).1
  exact jacobi_source_sde_of_eventually_identical_cutoffs n B hB ℱ hBa hind a b θ κ hκ ξ hξo
    X J
    (fun k => (hs k).1)
    (fun k => (hs k).2.1)
    (fun k => (hs k).2.2.2.2.1)
    (fun k => (hs k).2.2.2.1)
    (fun k => (hs k).2.2.2.2.2.2.1)
    (fun k i => ((hs k).2.2.2.2.2.2.2.1 i).2.2.1)
    (fun k => (hs k).2.2.2.2.2.2.2.2.1) hgood hevent

end LaguerreGeneral.Internal
