module

public import LaguerreEvolution.Internal.LaguerreTraceExponentialStrictSource
public import LaguerreEvolution.Internal.LaguerreStrictInitialApproximation
import Mathlib.Tactic

/-! Source Step 2 exponential trace moment at a weak-start limit of actual
strict source solutions. The common bound is derived from each solution's
own source SDE and a common bound on the initial traces. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_source_family_limit_trace_exponential_moment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i,IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i,StronglyAdapted ℱ (B i))
    (hind : ∀ i s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (S₀ κ : ℕ → ℝ) (hS₀ : ∀ j,0 ≤ S₀ j) (hκ : ∀ j,0 < κ j)
    (ξ : ℕ → Ω → Fin n → ℝ) (hξa : ∀ j,StronglyMeasurable[ℱ 0] (ξ j))
    (hξnonneg : ∀ j,∀ᵐ ω ∂P,∀ i,0 ≤ ξ j ω i)
    (hξtrace : ∀ j,∀ᵐ ω ∂P,laguerreTrace n (ξ j ω)=S₀ j)
    (hξgap : ∀ j,∀ᵐ ω ∂P,∀ i l,i ≠ l → κ j ≤ |ξ j ω i-ξ j ω l|)
    (hξo : ∀ j,∀ᵐ ω ∂P,StrictMono (ξ j ω))
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (hXa : ∀ j,StronglyAdapted ℱ (X j))
    (hXc : ∀ j,∀ᵐ ω ∂P,Continuous (fun t => X j t ω)) (hX0 : ∀ j,X j 0=ᵐ[P] ξ j)
    (hXn : ∀ j,∀ᵐ ω ∂P,∀ t i,0 ≤ X j t ω i)
    (hXo : ∀ j,∀ᵐ ω ∂P,∀ t,Monotone (X j t ω))
    (hXs : ∀ j,∀ᵐ ω ∂P,∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),Function.Injective (X j r.toNNReal ω))
    (hXd : ∀ j i,∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X j r.toNNReal ω) i) volume s t)
    (hXI : ∀ j i T,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X j t ω i)) T ∧
      (fun ω => X j T ω i-X j 0 ω i-
        ∫ r in Ioc (0 : ℝ) (T : ℝ),laguerreItoDrift n d θ (X j r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (Sbar : ℝ) (hSbar : ∀ j,S₀ j ≤ Sbar)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0)
    (hlim : ∀ᵐ ω ∂P,Tendsto (fun j => X j T ω) atTop (𝓝 (Y T ω)))
    (ε : ℝ) (hε : 0 ≤ ε)
    (hεT : ε*(Sbar+(laguerreTraceDimension n d θ+2)*(T : ℝ)) < 1) :
    Integrable (fun ω => Real.exp (ε*laguerreTrace n (Y T ω))) P ∧
      (∫ ω,Real.exp (ε*laguerreTrace n (Y T ω)) ∂P) ≤
        1/(1-ε*(Sbar+(laguerreTraceDimension n d θ+2)*(T : ℝ))) := by
  let A := fun j => S₀ j+(laguerreTraceDimension n d θ+2)*(T : ℝ)
  let Abar := Sbar+(laguerreTraceDimension n d θ+2)*(T : ℝ)
  have hA (j : ℕ) : ε*A j ≤ ε*Abar := by
    apply mul_le_mul_of_nonneg_left _ hε
    dsimp only [A,Abar]
    linarith only [hSbar j]
  have he (j : ℕ) := laguerre_source_trace_exponential_moment n B hB ℱ hBa hind hcross hjoint
    d θ (S₀ j) (κ j) hd hθ (hS₀ j) (hκ j) (ξ j) (hξa j) (hξnonneg j) (hξtrace j)
    (hξgap j) (hξo j) (X j) (hXa j) (hXc j) (hX0 j) (hXn j) (hXo j) (hXs j) (hXd j) (hXI j)
    T ε hε ((hA j).trans_lt hεT)
  have hbound (j : ℕ) : (∫ ω,Real.exp (ε*laguerreTrace n (X j T ω)) ∂P) ≤ 1/(1-ε*Abar) := by
    apply (he j).2.trans
    exact one_div_le_one_div_of_le (sub_pos.mpr hεT) (sub_le_sub_left (hA j) 1)
  have hcont : Continuous (fun z : Fin n → ℝ => Real.exp (ε*laguerreTrace n z)) :=
    Real.continuous_exp.comp (continuous_const.mul (laguerreTrace_continuous n))
  apply nonnegative_ae_limit_integral_bound
    (fun j ω => Real.exp (ε*laguerreTrace n (X j T ω))) _ (fun j => (he j).1)
    (fun _ => Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (hlim.mono fun ω hl => (hcont.tendsto (Y T ω)).comp hl)
    (1/(1-ε*Abar)) (by positivity) hbound

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_strict_approximation_limit_trace_exponential_moment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i,IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i,StronglyAdapted ℱ (B i))
    (hind : ∀ i s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j,i ≠ j → ∀ s t,s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (x : Fin n → ℝ) (hxo : Monotone x) (hxn : ∀ i,0 ≤ x i)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (hXa : ∀ j,StronglyAdapted ℱ (X j))
    (hXc : ∀ j,∀ᵐ ω ∂P,Continuous (fun t => X j t ω)) (hX0 : ∀ j,X j 0=ᵐ[P] fun _ω : Ω => laguerreStrictInitialState n x j)
    (hXn : ∀ j,∀ᵐ ω ∂P,∀ t i,0 ≤ X j t ω i)
    (hXo : ∀ j,∀ᵐ ω ∂P,∀ t,Monotone (X j t ω))
    (hXs : ∀ j,∀ᵐ ω ∂P,∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),Function.Injective (X j r.toNNReal ω))
    (hXd : ∀ j i,∀ᵐ ω ∂P,∀ s t,IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X j r.toNNReal ω) i) volume s t)
    (hXI : ∀ j i T,∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X j t ω i)) T ∧
      (fun ω => X j T ω i-X j 0 ω i-
        ∫ r in Ioc (0 : ℝ) (T : ℝ),laguerreItoDrift n d θ (X j r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (Y : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0)
    (hlim : ∀ᵐ ω ∂P,Tendsto (fun j => X j T ω) atTop (𝓝 (Y T ω)))
    (ε : ℝ) (hε : 0 ≤ ε)
    (hεT : ε*(laguerreTrace n x+(n : ℝ)^2+(laguerreTraceDimension n d θ+2)*(T : ℝ)) < 1) :
    Integrable (fun ω => Real.exp (ε*laguerreTrace n (Y T ω))) P ∧
      (∫ ω,Real.exp (ε*laguerreTrace n (Y T ω)) ∂P) ≤
        1/(1-ε*(laguerreTrace n x+(n : ℝ)^2+(laguerreTraceDimension n d θ+2)*(T : ℝ))) := by
  exact laguerre_source_family_limit_trace_exponential_moment n d θ hd hθ B hB ℱ hBa hind hcross hjoint
    (fun j => laguerreTrace n (laguerreStrictInitialState n x j)) laguerreStrictInitialGap
    (fun j => laguerreTrace_nonneg n _ (laguerreStrictInitialState_nonneg n x hxn j)) laguerreStrictInitialGap_pos
    (fun j _ω => laguerreStrictInitialState n x j) (fun _ => stronglyMeasurable_const)
    (fun j => Filter.Eventually.of_forall fun _ => laguerreStrictInitialState_nonneg n x hxn j)
    (fun _ => Filter.Eventually.of_forall fun _ => rfl)
    (fun j => Filter.Eventually.of_forall fun _ i l hil => laguerreStrictInitialState_gap n x hxo j i l hil)
    (fun j => Filter.Eventually.of_forall fun _ => laguerreStrictInitialState_strictMono n x hxo j)
    X hXa hXc hX0 hXn hXo hXs hXd hXI (laguerreTrace n x+(n : ℝ)^2)
    (laguerreStrictInitialState_trace_bound n x) Y T hlim ε hε hεT

end LaguerreGeneral.Internal
