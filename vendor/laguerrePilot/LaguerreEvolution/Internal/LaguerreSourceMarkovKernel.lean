module

public import LaguerreEvolution.Internal.NEWLaguerreSourceTransitionContinuity
public import LaguerreEvolution.Internal.DixonAndersonBoundaryKernel
import Mathlib.Tactic

/-! Measurable Markov kernels of the actual source Laguerre laws on the whole
ordered nonnegative chamber, including every weak initial configuration. -/

@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BoundedContinuousFunction
namespace LaguerreGeneral.Internal
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def laguerreSourceTransitionKernel (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) : Kernel (orderedNonnegativeChamber n) (orderedNonnegativeChamber n) where
  toFun x := (laguerreSourceTransitionFamily D d θ hd hθ T x : Measure (orderedNonnegativeChamber n))
  measurable' := measurable_measure_of_continuous_probability_family _
    ((continuous_laguerreSourceTransitionFamily D d θ hd hθ).comp
      (continuous_const.prodMk continuous_id))

lemma laguerreSourceTransitionKernel_apply (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedNonnegativeChamber n) :
    laguerreSourceTransitionKernel D d θ hd hθ T x =
      (laguerreSourceTransitionFamily D d θ hd hθ T x : Measure (orderedNonnegativeChamber n)) := rfl

instance laguerreSourceTransitionKernel_isMarkov (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    IsMarkovKernel (laguerreSourceTransitionKernel D d θ hd hθ T) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (laguerreSourceTransitionFamily D d θ hd hθ T x : Measure (orderedNonnegativeChamber n))
    infer_instance

lemma laguerreSourceTransitionKernel_moment (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedNonnegativeChamber n) (k : ℕ) (p : symmetricDegreeSubmodule n k) :
    (∫ y,MvPolynomial.eval y.val p.val ∂laguerreSourceTransitionKernel D d θ hd hθ T x) =
      MvPolynomial.eval x.val (degreeLinearFlow n k (laguerreDegreeLinearMap n k d θ) p (T : ℝ)).val :=
  laguerreSourceTransitionFamily_moment D d θ hd hθ T x k p

lemma laguerreSourceTransitionKernel_source_law (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedNonnegativeChamber n)
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {E : SourceBrownianBasis n Ξ Q} (S : LaguerreSourceSolution E d θ x) :
    (laguerreSourceTransitionKernel D d θ hd hθ T x).map Subtype.val=Q.map (S.Y T) := by
  change (laguerreSourceTransitionFamily D d θ hd hθ T x : Measure (orderedNonnegativeChamber n)).map Subtype.val = _
  rw [laguerreSourceTransitionFamily_eq_law D d θ hd hθ T x S]
  exact S.law_map T

lemma laguerreSourceTransitionKernel_polynomial_integrable (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedNonnegativeChamber n) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun y => MvPolynomial.eval y.val p) (laguerreSourceTransitionKernel D d θ hd hθ T x) := by
  let S := selectedLaguerreSourceSolution D d θ hd hθ x
  rw [laguerreSourceTransitionKernel_apply,laguerreSourceTransitionFamily]
  change Integrable (fun y : orderedNonnegativeChamber n => MvPolynomial.eval y.val p) (S.law T : Measure (orderedNonnegativeChamber n))
  rw [S.law_eq_map_orderedMarginalRV]
  apply (integrable_map_measure
    (p.continuous_eval.comp continuous_subtype_val).aestronglyMeasurable
    (S.measurable_orderedMarginalRV T).aemeasurable).mpr
  exact (S.polynomial_integrable T p).congr
    ((S.orderedMarginalRV_ae_eq T).mono fun _ h => congrArg (fun z => MvPolynomial.eval z p) h.symm)

lemma laguerreSourceTransitionKernel_exponential_integrable (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (T : ℝ≥0) (x : orderedNonnegativeChamber n) :
    ∃ ε : ℝ,0 < ε ∧ Integrable (fun y => Real.exp (ε*∑ i,y.val i))
      (laguerreSourceTransitionKernel D d θ hd hθ T x) := by
  let S := selectedLaguerreSourceSolution D d θ hd hθ x
  obtain ⟨ε,M,hε,he,_hm⟩ := S.exponential T
  refine ⟨ε,hε,?_⟩
  rw [laguerreSourceTransitionKernel_apply,laguerreSourceTransitionFamily]
  change Integrable (fun y : orderedNonnegativeChamber n => Real.exp (ε*∑ i,y.val i)) (S.law T : Measure (orderedNonnegativeChamber n))
  rw [S.law_eq_map_orderedMarginalRV]
  apply (integrable_map_measure (by fun_prop : AEStronglyMeasurable
      (fun y : orderedNonnegativeChamber n => Real.exp (ε*∑ i,y.val i)) (P.map (S.orderedMarginalRV T)))
    (S.measurable_orderedMarginalRV T).aemeasurable).mpr
  exact (he T le_rfl).congr ((S.orderedMarginalRV_ae_eq T).mono fun _ h =>
    congrArg (fun z => Real.exp (ε*laguerreTrace n z)) h.symm)

lemma laguerreSourceTransitionKernel_zero (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) :
    laguerreSourceTransitionKernel D d θ hd hθ 0=Kernel.id := by
  ext x s hs
  change (laguerreSourceTransitionFamily D d θ hd hθ 0 x : Measure (orderedNonnegativeChamber n)) s=(Measure.dirac x) s
  rw [laguerreSourceTransitionFamily_zero]

lemma continuous_laguerreSourceTransitionKernel_integral (D : SourceBrownianBasis n Ω P)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : (1/2 : ℝ) ≤ θ)
    (f : orderedNonnegativeChamber n →ᵇ ℝ) :
    Continuous (fun z : ℝ≥0 × orderedNonnegativeChamber n =>
      ∫ y,f y ∂laguerreSourceTransitionKernel D d θ hd hθ z.1 z.2) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
    (continuous_laguerreSourceTransitionFamily D d θ hd hθ)

end LaguerreGeneral.Internal
