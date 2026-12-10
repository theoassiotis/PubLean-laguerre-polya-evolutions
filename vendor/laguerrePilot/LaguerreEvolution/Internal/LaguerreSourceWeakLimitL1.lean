module

public import LaguerreEvolution.Internal.LaguerreWeakLimitL1
public import LaguerreEvolution.Internal.LaguerreSourceL1PathControl
import Mathlib.Tactic

/-! Actual source SDE contraction supplies the L1 convergence rate of the
strict-source approximation family to its continuous weak-start limit. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_source_weak_limit_l1
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ : ℝ) (hθ : 0 ≤ θ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (x : Fin n → ℝ) (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : ∀ k, StronglyAdapted ℱ (X k))
    (hXc : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t => X k t ω))
    (hX0 : ∀ k, X k 0 =ᵐ[P] fun _ω : Ω => laguerreStrictInitialState n x k)
    (hXn : ∀ k, ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X k t ω i)
    (hXo : ∀ k, ∀ᵐ ω ∂P, ∀ t, Monotone (X k t ω))
    (hXs : ∀ k, ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X k r.toNNReal ω))
    (hXd : ∀ k i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X k r.toNNReal ω) i) volume s t)
    (hXI : ∀ k i T, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
        (fun t ω => laguerreItoDiffusion (X k t ω i)) T ∧
      (fun ω => X k T ω i-X k 0 ω i-
        ∫ r in Ioc (0 : ℝ) (T : ℝ), laguerreItoDrift n d θ (X k r.toNNReal ω) i)
        =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hconv : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => X k t ω) atTop (𝓝 (Y t ω))) :
    ∀ k T, Integrable (fun ω => ∑ i, |X k T ω i-Y T ω i|) P ∧
      (∫ ω, ∑ i, |X k T ω i-Y T ω i| ∂P) ≤ 2*(n : ℝ)^2*(1/16 : ℝ)^k := by
  apply laguerre_weak_limit_l1_of_pair_contraction P n x X Y hconv
  intro k m T
  let c := ∑ i, |laguerreStrictInitialState n x k i-laguerreStrictInitialState n x m i|
  have heq : (fun ω => ∑ i, |X k 0 ω i-X m 0 ω i|) =ᵐ[P] (fun _ω : Ω => c) := by
    filter_upwards [hX0 k,hX0 m] with ω hk hm
    simp only [hk,hm,c]
  have hD0 : Integrable (fun ω => ∑ i, |X k 0 ω i-X m 0 ω i|) P :=
    (integrable_congr heq).mpr (integrable_const _)
  have hh := laguerre_synchronous_l1_contraction n d θ hθ B hB ℱ hBa hind
    (X k) (X m) (hXa k) (hXa m) (hXc k) (hXc m) (hXn k) (hXn m) (hXo k) (hXo m)
    (hXs k) (hXs m) (hXd k) (hXd m) (hXI k) (hXI m) hD0 T
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  rw [integral_congr_ae heq,integral_const]
  simp only [probReal_univ,one_smul,c]

end LaguerreGeneral.Internal
