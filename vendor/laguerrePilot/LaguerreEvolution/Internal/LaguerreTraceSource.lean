module

public import LaguerreEvolution.Internal.LaguerreTraceExit
import Mathlib.Tactic

/-! The literal source coordinate SDE implies the exact trace equation and
its closed trace-exit probability estimate. The drift cancellation is proved
from the actual rational coefficients, including entrance from collisions:
separation is required only for almost every positive time. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_source_trace_equation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hsep : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      Function.Injective (X r.toNNReal ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X r.toNNReal ω) i) volume s t)
    (hSDE : ∀ᵐ ω ∂P, ∀ t i, X t ω i-X 0 ω i =
      laguerreTraceNoise n B hB ℱ hBa hind X hXa hXc i t ω+
        ∫ r in Ioc (0 : ℝ) (t : ℝ),laguerreItoDrift n d θ (X r.toNNReal ω) i) :
    ∀ᵐ ω ∂P, ∀ t, laguerreTrace n (X t ω) =
      laguerreTrace n (X 0 ω)+laguerreTraceDimension n d θ*(t : ℝ)+
        ∑ i,laguerreTraceNoise n B hB ℱ hBa hind X hXa hXc i t ω := by
  filter_upwards [hSDE,hsep,ae_all_iff.mpr ha] with ω hs hsepω haω
  intro t
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hs t i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hsum
  have hdi (i : Fin n) : IntegrableOn
      (fun r : ℝ => laguerreItoDrift n d θ (X r.toNNReal ω) i) (Ioc (0 : ℝ) (t : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp (haω i 0 t)
  have hd : (∑ i,∫ r in Ioc (0 : ℝ) (t : ℝ),laguerreItoDrift n d θ (X r.toNNReal ω) i)=
      laguerreTraceDimension n d θ*(t : ℝ) := by
    rw [← integral_finsetSum _ (fun i _ => hdi i)]
    calc
      _ = ∫ _r in Ioc (0 : ℝ) (t : ℝ),laguerreTraceDimension n d θ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show Ioc (0 : ℝ) (t : ℝ) ⊆ Ioi 0 from fun _ hr => hr.1) hsepω] with r hr
        exact laguerreItoDrift_sum n d θ _ hr
      _ = _ := by
        rw [setIntegral_const,Real.volume_real_Ioc_of_le t.coe_nonneg,sub_zero,smul_eq_mul,mul_comm]
  rw [hd] at hsum
  change laguerreTrace n (X t ω)-laguerreTrace n (X 0 ω)=_ at hsum
  linarith only [hsum]

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_source_trace_closed_exit_probability_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (d θ : ℝ) (hd : 0 ≤ d) (hθ : 0 ≤ θ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (hsep : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      Function.Injective (X r.toNNReal ω))
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X r.toNNReal ω) i) volume s t)
    (hSDE : ∀ᵐ ω ∂P, ∀ t i, X t ω i-X 0 ω i =
      laguerreTraceNoise n B hB ℱ hBa hind X hXa hXc i t ω+
        ∫ r in Ioc (0 : ℝ) (t : ℝ),laguerreItoDrift n d θ (X r.toNNReal ω) i)
    (S₀ : ℝ) (hinit : ∀ᵐ ω ∂P, laguerreTrace n (X 0 ω)=S₀)
    (R : ℝ) (hR : 0 < R) (h₀R : S₀ ≤ R) (T : ℝ≥0) :
    P.real (closedPrefixEvent (fun t ω => R-laguerreTrace n (X t ω)) T) ≤
      (S₀+laguerreTraceDimension n d θ*(T : ℝ))/R := by
  have heq := laguerre_source_trace_equation n d θ B hB ℱ hBa hind X hXa hXc hsep ha hSDE
  apply laguerre_trace_closed_exit_probability_bound n B hB ℱ hBa hind X hXa hXc hX
    S₀ (laguerreTraceDimension n d θ) (laguerreTraceDimension_nonneg n d θ hd hθ)
    _ hinit R hR h₀R T
  filter_upwards [heq,hinit] with ω he hi t
  simpa only [hi] using he t

end LaguerreGeneral.Internal
