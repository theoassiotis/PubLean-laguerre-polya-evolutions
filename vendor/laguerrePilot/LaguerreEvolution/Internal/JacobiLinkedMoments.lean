module

public import LaguerreEvolution.Internal.JacobiMomentFlow
public import LaguerreEvolution.Internal.JacobiDegreeFlowLink
public import LaguerreEvolution.Internal.DixonAndersonInitialMoments
import Mathlib.Tactic

/-! Moment-level Jacobi intertwining for GIVEN SDE representations. Actual
Dixon–Anderson starting-law data produces the initial moment link. Source
link integrals at an observation time retain an explicit strict-state premise. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_linked_degree_moments {Ω Ψ : Type*} {mΩ : MeasurableSpace Ω} {mΨ : MeasurableSpace Ψ}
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
    (k : ℕ)
    (hinit : ∀ q : symmetricDegreeSubmodule n k,
      (∫ η, MvPolynomial.eval (Y 0 η) q.val ∂Q) =
        ∫ ω, MvPolynomial.eval (X 0 ω) (linkDegreeLinearMap n k θ hθ q).val ∂P)
    (p : symmetricDegreeSubmodule n k) (T : ℝ≥0) :
    (∫ η, MvPolynomial.eval (Y T η) p.val ∂Q) =
      ∫ ω, MvPolynomial.eval (X T ω) (linkDegreeLinearMap n k θ hθ p).val ∂P := by
  have hy := jacobi_degree_moments_eq_flow n a b θ C hC 𝒢 hCa hindY hcrossY hjointY
    Y hYa hYc hYcube haY hYI hYsep k p T
  have hx := jacobi_degree_moments_eq_flow (n + 1) (a - 1) (b - 1) θ B hB ℱ hBa hindX hcrossX hjointX
    X hXa hXc hXcube haX hXI hXsep k (linkDegreeLinearMap n k θ hθ p) T
  rw [hy, hinit (degreeLinearFlow n k (jacobiDegreeLinearMap n k a b θ) p (T : ℝ)),
    jacobi_degree_flow_link n k θ hθ a b p (T : ℝ)]
  exact hx.symm

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_dixonAnderson_degree_moments {Ω Ψ : Type*} {mΩ : MeasurableSpace Ω} {mΨ : MeasurableSpace Ψ}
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
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (hX₀ : X 0 =ᵐ[P] (fun _ => x))
    (hY₀law : Measure.map (Y 0) Q = dixonAndersonMeasureExpr n θ x)
    (k : ℕ) (p : symmetricDegreeSubmodule n k) (T : ℝ≥0) :
    (∫ η, MvPolynomial.eval (Y T η) p.val ∂Q) =
      ∫ ω, MvPolynomial.eval (X T ω) (linkDegreeLinearMap n k θ hθ p).val ∂P := by
  have hinit := dixonAnderson_initial_degree_moments P Q n k θ hθ x hx (X 0) (Y 0)
    ((hYa 0).mono (𝒢.le 0)).measurable.aemeasurable hX₀ hY₀law
  exact jacobi_linked_degree_moments n θ hθ a b B hB ℱ hBa hindX hcrossX hjointX X hXa hXc hXcube haX hXI hXsep C hC 𝒢 hCa hindY hcrossY hjointY Y hYa hYc hYcube haY hYI hYsep k hinit p T

set_option backward.isDefEq.respectTransparency false in
lemma jacobi_dixonAnderson_link_expectation {Ω Ψ : Type*} {mΩ : MeasurableSpace Ω} {mΨ : MeasurableSpace Ψ}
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
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (hX₀ : X 0 =ᵐ[P] (fun _ => x))
    (hY₀law : Measure.map (Y 0) Q = dixonAndersonMeasureExpr n θ x)
    (k : ℕ) (p : symmetricDegreeSubmodule n k) (T : ℝ≥0)
    (hXT : ∀ᵐ ω ∂P, StrictMono (X T ω)) :
    Integrable (fun η => MvPolynomial.eval (Y T η) p.val) Q ∧
      Integrable (fun ω => dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p.val) (X T ω)) P ∧
      (∫ η, MvPolynomial.eval (Y T η) p.val ∂Q) =
        ∫ ω, dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p.val) (X T ω) ∂P := by
  have hpoly := jacobi_dixonAnderson_degree_moments n θ hθ a b B hB ℱ hBa hindX hcrossX hjointX X hXa hXc hXcube haX hXI hXsep C hC 𝒢 hCa hindY hcrossY hjointY Y hYa hYc hYcube haY hYI hYsep x hx hX₀ hY₀law k p T
  have hp := ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1
  have hlink := link_polynomial_expectation_of_strict P n θ hθ (X T)
    ((hXa T).mono (ℱ.le T)).measurable.aemeasurable (hXcube.mono fun _ h => h T) hXT p.val hp
  refine ⟨integrable_polynomial_of_ae_unitCube n Q (Y T)
    ((hYa T).mono (𝒢.le T)).measurable.aemeasurable (hYcube.mono fun _ h => h T) p.val, hlink.1, ?_⟩
  rw [hlink.2]
  exact hpoly

end LaguerreGeneral.Internal
