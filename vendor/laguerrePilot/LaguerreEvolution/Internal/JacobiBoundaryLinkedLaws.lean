module

public import LaguerreEvolution.Internal.JacobiLinkedMoments
public import LaguerreEvolution.Internal.DixonAndersonBoundaryInitialMoments
import Mathlib.Tactic

/-! Given-SDE Jacobi law intertwining on the whole weak ordered cube, with the
correct boundary initial law and no strict upper observation assumption. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_boundary_dixonAnderson_degree_moments {Ω Ψ : Type*} {mΩ : MeasurableSpace Ω} {mΨ : MeasurableSpace Ψ}
    {P : Measure Ω} {Q : Measure Ψ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (a b : ℝ)
    (B : Fin (n + 1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hindX : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcrossX : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjointX : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin (n + 1) → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXcube : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin (n + 1) → ℝ) 1)
    (haX : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift (n + 1) (a - 1) (b - 1) θ (X r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift (n + 1) (a - 1) (b - 1) θ (X r.toNNReal ω) i) =ᵐ[P]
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
    (x : orderedUnitCube (n + 1)) (hX₀ : X 0 =ᵐ[P] (fun _ => x.val))
    (hY₀law : Measure.map (Y 0) Q = dixonAndersonBoundaryKernel n θ hθ x)
    (k : ℕ) (p : symmetricDegreeSubmodule n k) (T : ℝ≥0) :
    (∫ η, MvPolynomial.eval (Y T η) p.val ∂Q) =
      ∫ ω, MvPolynomial.eval (X T ω) (linkDegreeLinearMap n k θ hθ p).val ∂P := by
  have hinit := dixonAnderson_boundary_initial_degree_moments P Q n k θ hθ x (X 0) (Y 0)
    ((hYa 0).mono (𝒢.le 0)).measurable.aemeasurable hX₀ hY₀law
  exact jacobi_linked_degree_moments n θ hθ a b
    B hB ℱ hBa hindX hcrossX hjointX X hXa hXc hXcube haX hXI hXsep
    C hC 𝒢 hCa hindY hcrossY hjointY Y hYa hYc hYcube haY hYI hYsep k hinit p T

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_boundary_dixonAnderson_marginal_law {Ω Ψ : Type*} {mΩ : MeasurableSpace Ω} {mΨ : MeasurableSpace Ψ}
    {P : Measure Ω} {Q : Measure Ψ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (a b : ℝ)
    (B : Fin (n + 1) → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hindX : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcrossX : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjointX : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X : ℝ≥0 → Ω → Fin (n + 1) → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXcube : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin (n + 1) → ℝ) 1)
    (haX : ∀ i, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun r : ℝ => jacobiItoDrift (n + 1) (a - 1) (b - 1) θ (X r.toNNReal ω) i) volume s t)
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => jacobiItoDiffusion (X t ω i)) S ∧
      (fun ω => X S ω i - X 0 ω i -
        ∫ r in Ioc (0 : ℝ) (S : ℝ), jacobiItoDrift (n + 1) (a - 1) (b - 1) θ (X r.toNNReal ω) i) =ᵐ[P]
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
    (x : orderedUnitCube (n + 1)) (hX₀ : X 0 =ᵐ[P] (fun _ => x.val))
    (hY₀law : Measure.map (Y 0) Q = dixonAndersonBoundaryKernel n θ hθ x)
    (T : ℝ≥0) (hXT : ∀ᵐ ω ∂P, Monotone (X T ω))
    (hYT : ∀ᵐ η ∂Q, Monotone (Y T η)) :
    Measure.map (Y T) Q = dixonAndersonBoundaryKernel n θ hθ ∘ₘ
      (Measure.map (X T) P).comap Subtype.val := by
  have hXm (t : ℝ≥0) : AEMeasurable (X t) P :=
    ((hXa t).mono (ℱ.le t)).measurable.aemeasurable
  have hYm (t : ℝ≥0) : AEMeasurable (Y t) Q :=
    ((hYa t).mono (𝒢.le t)).measurable.aemeasurable
  apply measure_eq_dixonAndersonBoundaryKernel_comp_of_symmetric_moments n θ hθ
    (Measure.map (X T) P) (Measure.map (Y T) Q)
  · exact (ae_map_iff (hXm T) (isClosed_orderedUnitCube (n + 1)).measurableSet).mpr
      (hXT.and (hXcube.mono fun _ h => h T))
  · exact (ae_map_iff (hYm T) (isClosed_orderedUnitCube n).measurableSet).mpr
      (hYT.and (hYcube.mono fun _ h => h T))
  · intro p hp
    rw [integral_map (hYm T) p.continuous_eval.aestronglyMeasurable,
      integral_map (hXm T) (linkPolynomialRepresentative n θ hθ p hp).continuous_eval.aestronglyMeasurable]
    let q : symmetricDegreeSubmodule n p.totalDegree :=
      ⟨p, (mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp, le_rfl⟩⟩
    exact jacobi_boundary_dixonAnderson_degree_moments n θ hθ a b
      B hB ℱ hBa hindX hcrossX hjointX X hXa hXc hXcube haX hXI hXsep
      C hC 𝒢 hCa hindY hcrossY hjointY Y hYa hYc hYcube haY hYI hYsep
      x hX₀ hY₀law p.totalDegree q T

end LaguerreGeneral.Internal
