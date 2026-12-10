module

public import LaguerreEvolution.Internal.RegularizedJacobiL1Bound
public import LaguerreEvolution.Internal.JacobiL1ErrorSmallness
import Mathlib.Tactic

/-! Uniform finite-horizon L¹ Cauchy comparison at fixed Jacobi drift cutoff.
The positive noise threshold precedes both scales and every actual solution pair. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma regularized_jacobi_vector_uniform_l1_cauchy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (d : ℕ) (B : Fin d → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (a b θ δ : ℝ) (hδ : 0 < δ) (T : ℝ≥0) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ ε η : ℝ, 0 ≤ ε → 0 ≤ η → ε ≤ τ → η ≤ τ →
    ∀
    (X Y : ℝ≥0 → Ω → Fin d → ℝ)
    (_hXa : StronglyAdapted ℱ X) (_hYa : StronglyAdapted ℱ Y)
    (_hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (_hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (_hX : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin d → ℝ) 1)
    (_hY : ∀ᵐ ω ∂P, ∀ t, Y t ω ∈ Icc (0 : Fin d → ℝ) 1)
    (_hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiNoiseRegularization ε (X t ω i)) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization d a b θ δ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (_hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiNoiseRegularization η (Y t ω i)) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),jacobiDriftRegularization d a b θ δ (Y r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H), (X 0=ᵐ[P] Y 0) → ∀ t : ℝ≥0, t ≤ T →
      (∫ ω,∑ i,|X t ω i-Y t ω i| ∂P) < ρ := by
  let L : ℝ := 2*|θ| * (|a+b|+d*(6/δ^2+8/δ^4))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨m,τ,hτ,hsmall⟩ := jacobi_l1_error_two_scale_small d L T ρ T.coe_nonneg hρ
  refine ⟨τ,hτ,?_⟩
  intro ε η hε hη he hh X Y hXa hYa hXc hYc hX hY hXI hYI h0 t ht
  have hzero : (∫ ω,∑ i,|X 0 ω i-Y 0 ω i| ∂P)=0 := by
    calc
      _ = ∫ _ω : Ω,(0 : ℝ) ∂P := integral_congr_ae (h0.mono fun ω h => by
        simp only [h,sub_self,abs_zero,Finset.sum_const_zero])
      _ = 0 := integral_zero Ω ℝ
  have h := regularized_jacobi_vector_l1_bound d B hB ℱ hBa hind a b θ δ ε η hδ hε hη
    X Y hXa hYa hXc hYc hX hY hXI hYI m T t ht
  let A := d/(m+1 : ℝ)+d*(12/(m+1 : ℝ)+6*(ε+η)*dyadicAbsoluteCurvatureCap m)*T
  have hA : 0 ≤ A := by
    have hc := dyadicAbsoluteCurvatureCap_nonneg m
    dsimp only [A]
    positivity
  have h' : (∫ ω,∑ i,|X t ω i-Y t ω i| ∂P) ≤ A*Real.exp (d*L*t) := by
    simpa only [hzero,zero_add,L,A] using h
  have hexp : Real.exp (d*L*(t : ℝ)) ≤ Real.exp (d*L*(T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (mul_nonneg (Nat.cast_nonneg d) hL))
  exact h'.trans_lt ((mul_le_mul_of_nonneg_left hexp hA).trans_lt (hsmall ε η hε hη he hh))

end LaguerreGeneral.Internal
