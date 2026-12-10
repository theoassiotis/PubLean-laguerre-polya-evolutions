module

public import LaguerreEvolution.Internal.JacobiMomentEquations
public import LaguerreEvolution.Internal.ForwardPolynomialFlow
import Mathlib.Tactic

/-! Actual finite-degree polynomial moment transport for GIVEN Jacobi SDE laws.
The moment integral equation is produced from the original SDE inputs. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_degree_moments_eq_flow {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    (k : ℕ) (p : symmetricDegreeSubmodule n k) (T : ℝ≥0) :
    (∫ ω, MvPolynomial.eval (X T ω) p.val ∂P) =
      ∫ ω, MvPolynomial.eval (X 0 ω)
        (degreeLinearFlow n k (jacobiDegreeLinearMap n k a b θ) p (T : ℝ)).val ∂P := by
  have hXm (t : ℝ≥0) : AEMeasurable (X t) P := ((hXa t).mono (ℱ.le t)).measurable.aemeasurable
  let A := jacobiDegreeLinearMap n k a b θ
  let m : ℝ → Module.Dual ℝ (symmetricDegreeSubmodule n k) := fun t =>
    (cubePolynomialMean n P (X t.toNNReal) (hXm _) (hcube.mono fun _ h => h _)).comp
      (symmetricDegreeSubmodule n k).subtype
  have hm (t : ℝ) (q : symmetricDegreeSubmodule n k) : m t q =
      ∫ ω, MvPolynomial.eval (X t.toNNReal ω) q.val ∂P := rfl
  have hc (q : symmetricDegreeSubmodule n k) : ContinuousOn (fun t => m t q) (Ici (0 : ℝ)) :=
    ((compact_polynomial_expectation_time n X hXm hXc hcube q.val).1.comp continuous_real_toNNReal).continuousOn
  have hA (q : symmetricDegreeSubmodule n k) : (A q).val =
      jacobiPolynomialRepresentative n a b θ q.val ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1 := rfl
  have heq (t : ℝ) (ht : t ∈ Ici 0) (q : symmetricDegreeSubmodule n k) :
      m t q = m 0 q + ∫ s in (0 : ℝ)..t, m s (A q) := by
    have h := (jacobi_polynomial_moment_integral n a b θ B hB ℱ hBa hind hcross hjoint
      X hXa hXc hcube ha hXI hsep q.val ((mem_symmetricDegreeSubmodule n k q.val).mp q.property).1).2 t ht
    simpa only [hm, hA, Real.toNNReal_zero] using h
  have h := degreeMoments_eq_flow_of_scalar_integral_eq_Ici n k A (m 0) m hc heq
    (T : ℝ) T.coe_nonneg p
  simpa only [hm, Real.toNNReal_coe, Real.toNNReal_zero, A] using h

end LaguerreGeneral.Internal
