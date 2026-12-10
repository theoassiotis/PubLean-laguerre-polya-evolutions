module

public import LaguerreGeneral.Frozen.Probability
public import LaguerreGeneral.Internal.KernelBasics
public import LaguerreGeneral.Internal.DegreeLinearMaps
public import LaguerreEvolution.Internal.CompactPolynomialMoments
import Mathlib.Tactic

/-! Actual starting-law and strict-state Dixon–Anderson polynomial moments.
No measurable transition kernel or weak-chamber extension is postulated. -/

public section

open Set MeasureTheory
open scoped NNReal BigOperators

namespace LaguerreGeneral.Internal

lemma dixonAnderson_initial_polynomial_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (Z : Ω → Fin n → ℝ) (hZm : AEMeasurable Z P)
    (hLaw : Measure.map Z P = dixonAndersonMeasureExpr n θ x)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    Integrable (fun ω => MvPolynomial.eval (Z ω) p) P ∧
      (∫ ω, MvPolynomial.eval (Z ω) p ∂P) = MvPolynomial.eval x (linkPolynomialRepresentative n θ hθ p hp) := by
  let := dixonAnderson_probability_of_pos n θ hθ x hx
  have hInt : Integrable (fun y => MvPolynomial.eval y p) (Measure.map Z P) := by
    rw [hLaw]
    exact polynomial_integrable_of_finite n θ x p
  refine ⟨(integrable_map_measure p.continuous_eval.aestronglyMeasurable hZm).mp hInt, ?_⟩
  rw [← integral_map hZm p.continuous_eval.aestronglyMeasurable, hLaw]
  exact (linkPolynomialRepresentative_spec n θ hθ p hp).2.2 x hx

lemma link_polynomial_expectation_of_strict {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (X : Ω → Fin (n + 1) → ℝ) (hXm : AEMeasurable X P)
    (hcube : ∀ᵐ ω ∂P, X ω ∈ Icc (0 : Fin (n + 1) → ℝ) 1)
    (hstrict : ∀ᵐ ω ∂P, StrictMono (X ω))
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    Integrable (fun ω => dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) (X ω)) P ∧
      (∫ ω, dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) (X ω) ∂P) =
        ∫ ω, MvPolynomial.eval (X ω) (linkPolynomialRepresentative n θ hθ p hp) ∂P := by
  have heq : (fun ω => dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) (X ω)) =ᵐ[P]
      (fun ω => MvPolynomial.eval (X ω) (linkPolynomialRepresentative n θ hθ p hp)) :=
    hstrict.mono fun _ hx => (linkPolynomialRepresentative_spec n θ hθ p hp).2.2 _ hx
  exact ⟨(integrable_polynomial_of_ae_unitCube (n + 1) P X hXm hcube _).congr heq.symm,
    integral_congr_ae heq⟩

lemma dixonAnderson_initial_degree_moments {Ω Ψ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ψ] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ψ) (n k : ℕ) (θ : ℝ) (hθ : 0 < θ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (X₀ : Ω → Fin (n + 1) → ℝ) (Y₀ : Ψ → Fin n → ℝ)
    (hY₀m : AEMeasurable Y₀ Q) (hX₀ : X₀ =ᵐ[P] (fun _ => x))
    (hLaw : Measure.map Y₀ Q = dixonAndersonMeasureExpr n θ x) :
    ∀ p : symmetricDegreeSubmodule n k, (∫ η, MvPolynomial.eval (Y₀ η) p.val ∂Q) =
      ∫ ω, MvPolynomial.eval (X₀ ω) (linkDegreeLinearMap n k θ hθ p).val ∂P := by
  intro p
  have hp := ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1
  have he := (dixonAnderson_initial_polynomial_moments Q n θ hθ x hx Y₀ hY₀m hLaw p.val hp).2
  have hc : (∫ ω, MvPolynomial.eval (X₀ ω) (linkDegreeLinearMap n k θ hθ p).val ∂P) =
      MvPolynomial.eval x (linkDegreeLinearMap n k θ hθ p).val :=
    integral_eq_const (hX₀.mono fun ω hω => by rw [hω])
  rw [hc]
  exact he

end LaguerreGeneral.Internal
