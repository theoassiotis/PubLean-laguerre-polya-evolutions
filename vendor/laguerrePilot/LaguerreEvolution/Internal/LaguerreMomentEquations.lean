module

public import LaguerreEvolution.Internal.LaguerrePolynomialIto
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Actual Laguerre scalar moment equations. Time continuity follows from the
actual integrable generator rate, with no compact state assumption. -/
@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
namespace LaguerreGeneral.Internal

lemma scalar_integral_equation_continuousOn_Ici (m g : ℝ → ℝ) (c : ℝ)
    (hg : ∀ T : ℝ≥0, IntervalIntegrable g volume 0 T)
    (heq : ∀ t ∈ Ici (0 : ℝ), m t=c+∫ s in (0 : ℝ)..t,g s) :
    ContinuousOn m (Ici 0) := by
  intro t ht
  change 0 ≤ t at ht
  let T : ℝ≥0 := ⟨t+1,by linarith only [ht]⟩
  have hprim : ContinuousOn (fun x => c+∫ s in (0 : ℝ)..x,g s) (Icc 0 (T : ℝ)) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (hg T)
      (show (0 : ℝ) ∈ uIcc (0 : ℝ) (T : ℝ) from left_mem_uIcc)
    rw [uIcc_of_le T.coe_nonneg] at h
    exact continuousOn_const.add h
  have hm : ContinuousOn m (Icc 0 (T : ℝ)) :=
    hprim.congr (fun x hx => heq x hx.1)
  apply (hm t ⟨ht,by change t ≤ t+1; linarith⟩).mono_of_mem_nhdsWithin
  have hlt : t < (T : ℝ) := by change t < t+1; linarith
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with s hs hsT
  exact ⟨hs,hsT.le⟩

set_option backward.isDefEq.respectTransparency false in
lemma laguerre_polynomial_moment_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (d θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hpos : ∀ᵐ ω ∂P, ∀ t i, 0 ≤ X t ω i)
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => laguerreItoDrift n d θ (X r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => laguerreItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), laguerreItoDrift n d θ (X r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hsep : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (henergy : ∀ i T, Integrable (fun z => horizonIntegrand
      (fun t ω => MvPolynomial.eval (X t ω) (MvPolynomial.pderiv i p) *
        laguerreItoDiffusion (X t ω i)) T z ^ 2) (volume.prod P))
    (hpInt : ∀ T, Integrable (fun ω => MvPolynomial.eval (X T ω) p) P)
    (hprod : ∀ T : ℝ≥0, Integrable (fun z : ℝ × Ω =>
      MvPolynomial.eval (X z.1.toNNReal z.2) (laguerrePolynomialRepresentative n d θ p hp))
        ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P)) :
    ContinuousOn (fun t : ℝ => ∫ ω, MvPolynomial.eval (X t.toNNReal ω) p ∂P) (Ici 0) ∧
      ∀ T ∈ Ici (0 : ℝ), (∫ ω, MvPolynomial.eval (X T.toNNReal ω) p ∂P) =
        (∫ ω, MvPolynomial.eval (X 0 ω) p ∂P) +
          ∫ s in (0 : ℝ)..T, (∫ ω, MvPolynomial.eval (X s.toNNReal ω)
            (laguerrePolynomialRepresentative n d θ p hp) ∂P) := by
  have hd := laguerre_polynomial_dynkin_expectation n d θ B hB ℱ hBa hind hcross hjoint
    X hXa hXc hpos ha hXI hsep p hp henergy hpInt
  have heq (T : ℝ) (hT : T ∈ Ici 0) : (∫ ω, MvPolynomial.eval (X T.toNNReal ω) p ∂P) =
      (∫ ω, MvPolynomial.eval (X 0 ω) p ∂P) +
        ∫ s in (0 : ℝ)..T, (∫ ω, MvPolynomial.eval (X s.toNNReal ω)
          (laguerrePolynomialRepresentative n d θ p hp) ∂P) := by
    have h := hd.2 T.toNNReal
    rw [← integral_integral_swap (hprod T.toNNReal)] at h
    rw [Real.coe_toNNReal T hT] at h
    rw [intervalIntegral.integral_of_le hT]
    exact h
  refine ⟨scalar_integral_equation_continuousOn_Ici _ _ _ ?_ heq,heq⟩
  intro T
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr (hprod T).integral_prod_left

end LaguerreGeneral.Internal
