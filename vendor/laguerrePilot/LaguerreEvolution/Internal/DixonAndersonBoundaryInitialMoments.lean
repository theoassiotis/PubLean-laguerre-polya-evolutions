module

public import LaguerreEvolution.Internal.DixonAndersonBoundaryMixture
import Mathlib.Tactic

/-! Initial moment data is produced from the actual weak-boundary link law. -/

public section

open Set MeasureTheory ProbabilityTheory

namespace LaguerreGeneral.Internal

lemma dixonAnderson_boundary_initial_polynomial_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (x : orderedUnitCube (n + 1))
    (Z : Ω → Fin n → ℝ) (hZm : AEMeasurable Z P)
    (hLaw : Measure.map Z P = dixonAndersonBoundaryKernel n θ hθ x)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    Integrable (fun ω => MvPolynomial.eval (Z ω) p) P ∧
      (∫ ω, MvPolynomial.eval (Z ω) p ∂P) =
        MvPolynomial.eval x.val (linkPolynomialRepresentative n θ hθ p hp) := by
  have hInt : Integrable (fun y => MvPolynomial.eval y p) (Measure.map Z P) := by
    rw [hLaw]
    exact (dixonAndersonBoundaryKernel_polynomial_integral n θ hθ x p hp).1
  refine ⟨(integrable_map_measure p.continuous_eval.aestronglyMeasurable hZm).mp hInt, ?_⟩
  rw [← integral_map hZm p.continuous_eval.aestronglyMeasurable, hLaw]
  exact (dixonAndersonBoundaryKernel_polynomial_integral n θ hθ x p hp).2

lemma dixonAnderson_boundary_initial_degree_moments {Ω Ψ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ψ] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ψ) (n k : ℕ) (θ : ℝ) (hθ : 0 < θ) (x : orderedUnitCube (n + 1))
    (X₀ : Ω → Fin (n + 1) → ℝ) (Y₀ : Ψ → Fin n → ℝ)
    (hY₀m : AEMeasurable Y₀ Q) (hX₀ : X₀ =ᵐ[P] (fun _ => x.val))
    (hLaw : Measure.map Y₀ Q = dixonAndersonBoundaryKernel n θ hθ x) :
    ∀ p : symmetricDegreeSubmodule n k,
      (∫ η, MvPolynomial.eval (Y₀ η) p.val ∂Q) =
        ∫ ω, MvPolynomial.eval (X₀ ω) (linkDegreeLinearMap n k θ hθ p).val ∂P := by
  intro p
  have hp := ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1
  have he := (dixonAnderson_boundary_initial_polynomial_moments Q n θ hθ x Y₀ hY₀m hLaw p.val hp).2
  have hc : (∫ ω, MvPolynomial.eval (X₀ ω) (linkDegreeLinearMap n k θ hθ p).val ∂P) =
      MvPolynomial.eval x.val (linkDegreeLinearMap n k θ hθ p).val :=
    integral_eq_const (hX₀.mono fun ω hω => by rw [hω])
  rw [hc]
  exact he

end LaguerreGeneral.Internal
