module

public import LaguerreEvolution.Internal.JacobiMomentFlow
public import LaguerreEvolution.Internal.OrderedMomentDeterminacy
import Mathlib.Tactic

/-! One-time marginal uniqueness for GIVEN Jacobi SDE representations.
The original stochastic hypotheses are explicit, as is weak ordering at the
observation time. No existence, Markov or path-law uniqueness is asserted. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_marginal_eq_of_initial_law_eq
    {Ω Ψ : Type*} {mΩ : MeasurableSpace Ω} {mΨ : MeasurableSpace Ψ}
    {P : Measure Ω} {Q : Measure Ψ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n : ℕ) (a b θ : ℝ)
    (B : Fin n → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hindX : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcrossX : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjointX : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXcube : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (haX : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (X r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift n a b θ (X r.toNNReal ω) i) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hindX i) H)
    (hXsep : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (X r.toNNReal ω))
    (C : Fin n → ℝ≥0 → Ψ → ℝ) (hC : ∀ i, IsBrownianReal (C i) Q)
    (𝒢 : Filtration ℝ≥0 mΨ) (hCa : ∀ i, StronglyAdapted 𝒢 (C i))
    (hindY : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => C i t ω - C i s ω) inferInstance) (𝒢 s) Q)
    (hcrossY : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => C i t ω - C i s ω) (fun ω => C j t ω - C j s ω) Q)
    (hjointY : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (C i t ω - C i s ω, C j t ω - C j s ω)) inferInstance) (𝒢 s) Q)
    (Y : ℝ≥0 → Ψ → Fin n → ℝ) (hYa : StronglyAdapted 𝒢 Y)
    (hYc : ∀ᵐ ω ∂Q, Continuous (fun t => Y t ω))
    (hYcube : ∀ᵐ ω ∂Q, ∀ t, Y t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (haY : ∀ i, ∀ᵐ ω ∂Q, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift n a b θ (Y r.toNNReal ω) i) volume s t)
    (hYI : ∀ i S, ∃ H : predictableL2Closure 𝒢 Q,
      (H.val : ℝ × Ψ → ℝ) =ᵐ[volume.prod Q]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (Y t ω i)) S ∧
      (fun ω => Y S ω i - Y 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift n a b θ (Y r.toNNReal ω) i) =ᵐ[Q]
          itoTerminalIsometry (hC i).toIsPreBrownianReal 𝒢 (hCa i) (hindY i) H)
    (hYsep : ∀ᵐ ω ∂Q, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Function.Injective (Y r.toNNReal ω))
    (hinit : P.map (X 0) = Q.map (Y 0)) (T : ℝ≥0)
    (hXorder : ∀ᵐ ω ∂P, Monotone (X T ω))
    (hYorder : ∀ᵐ η ∂Q, Monotone (Y T η)) :
    P.map (X T) = Q.map (Y T) := by
  have hXm (t : ℝ≥0) : AEMeasurable (X t) P :=
    ((hXa t).mono (ℱ.le t)).measurable.aemeasurable
  have hYm (t : ℝ≥0) : AEMeasurable (Y t) Q :=
    ((hYa t).mono (𝒢.le t)).measurable.aemeasurable
  apply map_eq_of_ae_orderedCube_symmetric_moments P Q n (X T) (Y T) (hXm T) (hYm T)
  · exact hXorder.and (hXcube.mono fun _ h => h T)
  · exact hYorder.and (hYcube.mono fun _ h => h T)
  · intro p hp
    let q : symmetricDegreeSubmodule n p.totalDegree :=
      ⟨p, (mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp, le_rfl⟩⟩
    change (∫ ω, MvPolynomial.eval (X T ω) q.val ∂P) =
      ∫ η, MvPolynomial.eval (Y T η) q.val ∂Q
    rw [jacobi_degree_moments_eq_flow n a b θ B hB ℱ hBa hindX hcrossX hjointX
        X hXa hXc hXcube haX hXI hXsep p.totalDegree q T,
      jacobi_degree_moments_eq_flow n a b θ C hC 𝒢 hCa hindY hcrossY hjointY
        Y hYa hYc hYcube haY hYI hYsep p.totalDegree q T]
    let r := (degreeLinearFlow n p.totalDegree
      (jacobiDegreeLinearMap n p.totalDegree a b θ) q (T : ℝ)).val
    change (∫ ω, MvPolynomial.eval (X 0 ω) r ∂P) =
      ∫ η, MvPolynomial.eval (Y 0 η) r ∂Q
    rw [← integral_map (hXm 0) r.continuous_eval.aestronglyMeasurable,
      ← integral_map (hYm 0) r.continuous_eval.aestronglyMeasurable, hinit]

end LaguerreGeneral.Internal
