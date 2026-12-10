module

public import LaguerreEvolution.Internal.JacobiPolynomialIto
public import LaguerreEvolution.Internal.CompactProcessPolynomialMean
import Mathlib.Tactic

/-! Actual scalar moment integral equations and right-boundary derivatives for
GIVEN compact Jacobi SDE representations. No moment equation is an input. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_polynomial_moment_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ)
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
    (hcube : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift n a b θ (X r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hsep : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    Continuous (fun t : ℝ => ∫ ω, MvPolynomial.eval (X t.toNNReal ω) p ∂P) ∧
      ∀ T ∈ Ici (0 : ℝ), (∫ ω, MvPolynomial.eval (X T.toNNReal ω) p ∂P) =
        (∫ ω, MvPolynomial.eval (X 0 ω) p ∂P) +
          ∫ s in (0 : ℝ)..T, (∫ ω, MvPolynomial.eval (X s.toNNReal ω)
            (jacobiPolynomialRepresentative n a b θ p hp) ∂P) := by
  have hXm (t : ℝ≥0) : AEMeasurable (X t) P := ((hXa t).mono (ℱ.le t)).measurable.aemeasurable
  have hmp := compact_polynomial_expectation_time n X hXm hXc hcube p
  have hmq := compact_polynomial_expectation_time n X hXm hXc hcube (jacobiPolynomialRepresentative n a b θ p hp)
  have hd := jacobi_polynomial_dynkin_expectation n a b θ B hB ℱ hBa hind hcross hjoint
    X hXa hXc hcube ha hXI hsep p hp
  refine ⟨hmp.1.comp continuous_real_toNNReal, ?_⟩
  intro T hT
  have h := hd.2 T.toNNReal
  rw [(hmq.2 T.toNNReal).2] at h
  rw [Real.coe_toNNReal T hT] at h
  rw [intervalIntegral.integral_of_le hT]
  exact h

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_polynomial_moment_hasDerivWithinAt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (a b θ : ℝ)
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
    (hcube : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift n a b θ (X r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (hsep : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt
      (fun s : ℝ => ∫ ω, MvPolynomial.eval (X s.toNNReal ω) p ∂P)
      (∫ ω, MvPolynomial.eval (X t.toNNReal ω) (jacobiPolynomialRepresentative n a b θ p hp) ∂P)
      (Ici 0) t := by
  have heq := (jacobi_polynomial_moment_integral n a b θ B hB ℱ hBa hind hcross hjoint
    X hXa hXc hcube ha hXI hsep p hp).2
  have hXm (t : ℝ≥0) : AEMeasurable (X t) P := ((hXa t).mono (ℱ.le t)).measurable.aemeasurable
  have hq : Continuous (fun s : ℝ => ∫ ω, MvPolynomial.eval (X s.toNNReal ω)
      (jacobiPolynomialRepresentative n a b θ p hp) ∂P) :=
    (compact_polynomial_expectation_time n X hXm hXc hcube (jacobiPolynomialRepresentative n a b θ p hp)).1.comp continuous_real_toNNReal
  intro t ht
  have hpint := intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 t)
    hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  exact (hpint.const_add (∫ ω, MvPolynomial.eval (X 0 ω) p ∂P)).hasDerivWithinAt.congr heq (heq t ht)

end LaguerreGeneral.Internal
