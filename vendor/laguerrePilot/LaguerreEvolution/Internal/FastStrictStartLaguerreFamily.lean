module

public import LaguerreEvolution.Internal.StrictStartLaguerreSourceSDE
public import LaguerreEvolution.Internal.LaguerreStrictInitialApproximation
import Mathlib.Tactic

/-! Actual strict source families approximating every deterministic weak ordered
nonnegative start. The full true-martingale singular source contract is kept. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
theorem exists_fast_strict_start_laguerre_family
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (x : Fin n → ℝ) (hxo : Monotone x) (hxn : ∀ i, 0 ≤ x i) :
    ∃ X W : ℕ → ℝ≥0 → Ω → Fin n → ℝ, ∀ k : ℕ,
      StronglyAdapted ℱ (X k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => (X k) t ω)) ∧ ((X k) 0 =ᵐ[P] (fun _ω : Ω => laguerreStrictInitialState n x k)) ∧
      (∀ᵐ ω ∂P, ∀ t, (∀ i, 0 ≤ (X k) t ω i) ∧ StrictMono ((X k) t ω)) ∧
      StronglyAdapted ℱ (W k) ∧ (∀ᵐ ω ∂P, Continuous (fun t => (W k) t ω)) ∧
      (∀ i, Martingale (fun t ω => (W k) t ω i) ℱ P ∧
        (∀ t, MemLp (fun ω => (W k) t ω i) 2 P) ∧
        (∀ T, ∃ H : predictableL2Closure ℱ P,
          (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
            (fun t ω => laguerreItoDiffusion ((X k) t ω i)) T ∧
          (fun ω => (W k) T ω i) =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
        (∀ T, (∫ ω, (W k) T ω i ∂P) = 0) ∧
        ∀ T, (∫ ω, (W k) T ω i^2 ∂P) ≤ 4*(T : ℝ)*((laguerreTrace n (laguerreStrictInitialState n x k))+laguerreTraceDimension n d θ*(T : ℝ))) ∧
      (∀ i, ∃ (hKa : StronglyAdapted ℱ (fun t ω => laguerreItoDiffusion ((X k) t ω i)))
        (hKc : ∀ᵐ ω ∂P, Continuous (fun t => laguerreItoDiffusion ((X k) t ω i))),
        (fun t ω => (W k) t ω i) = continuousLocalIto (hB i) ℱ (hBa i) (hind i)
          (fun t ω => laguerreItoDiffusion ((X k) t ω i)) hKa hKc) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
        (fun r : ℝ => laguerreItoDrift n d θ ((X k) r.toNNReal ω) i) volume s t) ∧
      (∀ᵐ ω ∂P, ∀ T i, (X k) T ω i = (fun _ω : Ω => laguerreStrictInitialState n x k) ω i+
        (∫ r in Ioc (0 : ℝ) (T : ℝ), laguerreItoDrift n d θ ((X k) r.toNNReal ω) i)+(W k) T ω i) ∧
      (∀ i T, ∃ H : predictableL2Closure ℱ P,
        (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand
          (fun t ω => laguerreItoDiffusion ((X k) t ω i)) T ∧
        (fun ω => (X k) T ω i-(X k) 0 ω i-
          ∫ r in Ioc (0 : ℝ) (T : ℝ), laguerreItoDrift n d θ ((X k) r.toNNReal ω) i)
          =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H) ∧
      (∀ T, Integrable (fun ω => laguerreTrace n ((X k) T ω)) P ∧
        (∫ ω, laguerreTrace n ((X k) T ω) ∂P) ≤ (laguerreTrace n (laguerreStrictInitialState n x k))+laguerreTraceDimension n d θ*(T : ℝ)) ∧
      ∀ i T, Integrable (fun z => horizonIntegrand
        (fun t ω => laguerreItoDiffusion ((X k) t ω i)) T z^2) (volume.prod P) ∧
        (∫ z, horizonIntegrand (fun t ω => laguerreItoDiffusion ((X k) t ω i)) T z^2 ∂volume.prod P) ≤
          4*(T : ℝ)*((laguerreTrace n (laguerreStrictInitialState n x k))+laguerreTraceDimension n d θ*(T : ℝ)) := by
  have hex (k : ℕ) := exists_laguerre_uniformly_separated_source_sde
    n B hB ℱ hBa hind hcross hjoint d θ (laguerreTrace n (laguerreStrictInitialState n x k))
    (laguerreStrictInitialGap k) hd hθ
    (laguerreTrace_nonneg n _ (laguerreStrictInitialState_nonneg n x hxn k))
    (laguerreStrictInitialGap_pos k) (fun _ω : Ω => laguerreStrictInitialState n x k)
    stronglyMeasurable_const
    (Eventually.of_forall fun _ => laguerreStrictInitialState_nonneg n x hxn k)
    (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ i j hij => laguerreStrictInitialState_gap n x hxo k i j hij)
    (Eventually.of_forall fun _ => laguerreStrictInitialState_strictMono n x hxo k)
  choose X W hsol using hex
  exact ⟨X,W,hsol⟩

end LaguerreGeneral.Internal
