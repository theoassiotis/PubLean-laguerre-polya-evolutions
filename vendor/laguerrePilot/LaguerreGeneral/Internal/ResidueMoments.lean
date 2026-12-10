module

public import LaguerreGeneral.Internal.DirichletMoments
import Mathlib.Tactic

public section

open scoped BigOperators
open MeasureTheory

namespace LaguerreGeneral.Internal

/-- Integrability of each full residue monomial follows from the actual measure
transport and the proved finite Dirichlet mixed moment. -/
lemma integrable_residueWeightExpr_monomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (k : Fin (n + 1) → ℕ) :
    Integrable (fun y => ∏ j, residueWeightExpr n x y j ^ k j)
      (dixonAndersonMeasureExpr n θ x) := by
  have hi := integrable_simplexMonomial n θ hθ k
  rw [← dixonAnderson_map_residueChart n θ x hx] at hi
  have hc := hi.comp_aemeasurable (continuous_residueChart n x).measurable.aemeasurable
  have heq : simplexMonomial n k ∘ residueChart n x =
      fun y => ∏ j, residueWeightExpr n x y j ^ k j := by
    funext y
    simp only [Function.comp_apply, simplexMonomial, simplexWeights_residueChart n x hx y]
  rwa [heq] at hc

/-- Full mixed moments for the literal residue weights of the source measure. -/
lemma integral_residueWeightExpr_monomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (k : Fin (n + 1) → ℕ) :
    ∫ y, (∏ j, residueWeightExpr n x y j ^ k j) ∂dixonAndersonMeasureExpr n θ x =
      dirichletMomentExpr n θ k := by
  have h := integral_simplexMonomial n θ hθ k
  rw [← dixonAnderson_map_residueChart n θ x hx,
    integral_map (continuous_residueChart n x).measurable.aemeasurable
      (continuous_simplexMonomial n k).aestronglyMeasurable] at h
  have heq : (fun y => simplexMonomial n k (residueChart n x y)) =
      fun y => ∏ j, residueWeightExpr n x y j ^ k j := by
    funext y
    unfold simplexMonomial
    rw [simplexWeights_residueChart n x hx y]
  rwa [heq] at h

/-- Exchangeability of all residue-weight monomial moments, including permutations
which move the omitted simplex coordinate. -/
lemma integral_residueWeightExpr_monomial_perm (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (k : Fin (n + 1) → ℕ)
    (e : Equiv.Perm (Fin (n + 1))) :
    (∫ y, (∏ j, residueWeightExpr n x y j ^ k (e j)) ∂dixonAndersonMeasureExpr n θ x) =
      ∫ y, (∏ j, residueWeightExpr n x y j ^ k j) ∂dixonAndersonMeasureExpr n θ x := by
  calc
    _ = dirichletMomentExpr n θ (k ∘ e) := by
      simpa only [Function.comp_apply] using integral_residueWeightExpr_monomial n θ hθ x hx (k ∘ e)
    _ = dirichletMomentExpr n θ k := dirichletMomentExpr_perm n θ k e
    _ = _ := (integral_residueWeightExpr_monomial n θ hθ x hx k).symm

end LaguerreGeneral.Internal
