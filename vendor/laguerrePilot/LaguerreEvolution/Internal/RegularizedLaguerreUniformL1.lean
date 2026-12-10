module

public import LaguerreEvolution.Internal.RegularizedLaguerreL1Bound
public import LaguerreEvolution.Internal.JacobiL1ErrorSmallness
import Mathlib.Tactic

/-! Uniform finite-horizon L¹ Cauchy comparison at fixed Laguerre drift cutoff.
The positive noise threshold precedes both scales and every actual solution pair. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma regularized_laguerre_vector_uniform_l1_cauchy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω-B i s ω) inferInstance) (ℱ s) P)
    (d θ R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) (T : ℝ≥0) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ ε η : ℝ, 0 ≤ ε → 0 ≤ η → ε ≤ τ → η ≤ τ →
    ∀
    (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (_hXa : StronglyAdapted ℱ X) (_hYa : StronglyAdapted ℱ Y)
    (_hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (_hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (_hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreNoiseRegularization R ε (X t ω i)) S ∧
      (fun ω => X S ω i-X 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (X r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (_hYI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ)=ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreNoiseRegularization R η (Y t ω i)) S ∧
      (fun ω => Y S ω i-Y 0 ω i-
        ∫ r in Ioc (0 : ℝ) (S : ℝ),laguerreDriftRegularization n d θ R δ (Y r.toNNReal ω) i)=ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (_hU : ∀ t, Integrable (fun ω => ∑ i, |X t ω i - Y t ω i|) P)
    (_hDU : Continuous (fun t => ∫ ω, ∑ i, |X t ω i - Y t ω i| ∂P) ∧
      ∀ T : ℝ≥0,
        Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i|) P ∧
        (∫ ω, (∫ r in Ioc (0 : ℝ) (T : ℝ), ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i|) ∂P) =
          ∫ r in Ioc (0 : ℝ) (T : ℝ), (∫ ω, ∑ i, |X r.toNNReal ω i - Y r.toNNReal ω i| ∂P)) , (X 0=ᵐ[P] Y 0) → ∀ t : ℝ≥0, t ≤ T →
      (∫ ω,∑ i,|X t ω i-Y t ω i| ∂P) < ρ := by
  let L : ℝ := 2 * |θ| * n * (6 * R / δ ^ 2 + 8 * R ^ 3 / δ ^ 4)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨m,τ,hτ,hsmall⟩ := jacobi_l1_error_two_scale_small n L T ρ T.coe_nonneg hρ
  refine ⟨τ,hτ,?_⟩
  intro ε η hε hη he hh X Y hXa hYa hXc hYc hXI hYI hU hDU h0 t ht
  have hzero : (∫ ω,∑ i,|X 0 ω i-Y 0 ω i| ∂P)=0 := by
    calc
      _ = ∫ _ω : Ω,(0 : ℝ) ∂P := integral_congr_ae (h0.mono fun ω h => by
        simp only [h,sub_self,abs_zero,Finset.sum_const_zero])
      _ = 0 := integral_zero Ω ℝ
  have h := regularized_laguerre_vector_l1_bound n B hB ℱ hBa hind d θ R δ ε η hR hδ hε hη
    X Y hXa hYa hXc hYc hXI hYI hU hDU m T t ht
  let A := n/(m+1 : ℝ)+n*(12/(m+1 : ℝ)+6*(ε+η)*dyadicAbsoluteCurvatureCap m)*T
  have hA : 0 ≤ A := by
    have hc := dyadicAbsoluteCurvatureCap_nonneg m
    dsimp only [A]
    positivity
  have h' : (∫ ω,∑ i,|X t ω i-Y t ω i| ∂P) ≤ A*Real.exp (n*L*t) := by
    simpa only [hzero,zero_add,L,A] using h
  have hexp : Real.exp (n*L*(t : ℝ)) ≤ Real.exp (n*L*(T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (mul_nonneg (Nat.cast_nonneg n) hL))
  exact h'.trans_lt ((mul_le_mul_of_nonneg_left hexp hA).trans_lt (hsmall ε η hε hη he hh))

end LaguerreGeneral.Internal
