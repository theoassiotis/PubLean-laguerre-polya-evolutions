module

public import LaguerreGeneral.Internal.TranslationCalculus
public import LaguerreGeneral.Internal.LiftedPolynomialIntegral
public import LaguerreGeneral.Internal.CoefficientExpectationCalculus
public import LaguerreGeneral.Internal.EulerIntertwining
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial MeasureTheory

namespace LaguerreGeneral.Internal

lemma residueWeightExpr_shift (n : ℕ) (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) (t : ℝ) :
    residueWeightExpr n (fun i => x i + t) (fun i => y i + t) = residueWeightExpr n x y := by
  funext j
  simp only [residueWeightExpr_eq_prod, add_sub_add_right_eq_sub]

lemma eval_rootPolynomialLift_shift (n : ℕ) (r : MvPolynomial (Fin n) ℝ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) (t : ℝ) :
    MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) (fun i => x i + t) (rootPolynomialLift n r) =
      MvPolynomial.eval (fun i => y i + t) (elementarySubstitution n r) := by
  have hxt : StrictMono (fun i => x i + t) := fun i j hij => by
    simpa only [add_comm] using add_lt_add_right (hx hij) t
  have h := eval₂_rootPolynomialLift_residue n r (fun i => x i + t) hxt (fun i => y i + t)
  rwa [residueWeightExpr_shift] at h

lemma eval_b1_map_eq_eval₂_sum_pderiv (n : ℕ)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) (x w : Fin (n + 1) → ℝ) :
    MvPolynomial.eval x (b1Polynomial (n + 1) (MvPolynomial.map (MvPolynomial.eval w) P)) =
      MvPolynomial.eval₂ (MvPolynomial.eval w) x (∑ i, MvPolynomial.pderiv i P) := by
  simp only [b1Polynomial, MvPolynomial.pderiv_map, map_sum,
    MvPolynomial.eval₂_eq_eval_map]

/-- Differentiating common translation in the literal root-lift identity relates
lower B1 to upper B1 at the actual residue weights. -/
lemma b1_rootPolynomialLift_residue (n : ℕ) (r : MvPolynomial (Fin n) ℝ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) :
    b1Expr n (fun z => MvPolynomial.eval z (elementarySubstitution n r)) y =
      MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) x
        (∑ i, MvPolynomial.pderiv i (rootPolynomialLift n r)) := by
  have heq : (fun t : ℝ => MvPolynomial.eval (fun i => x i + t)
      (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) (rootPolynomialLift n r))) =
      fun t => MvPolynomial.eval (fun i => y i + t) (elementarySubstitution n r) := by
    funext t
    rw [← MvPolynomial.eval₂_eq_eval_map]
    exact eval_rootPolynomialLift_shift n r x hx y t
  have hleft := hasDerivAt_polynomial_shift (n + 1)
    (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) (rootPolynomialLift n r)) x 0
  rw [heq] at hleft
  have hright := hasDerivAt_polynomial_shift n (elementarySubstitution n r) y 0
  have hderiv := hleft.unique hright
  simp only [add_zero] at hderiv
  rw [eval_b1_map_eq_eval₂_sum_pderiv] at hderiv
  rw [b1Expr_polynomial_eval]
  exact hderiv.symm

lemma b1Polynomial_coefficientExpectation (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :
    b1Polynomial (n + 1) (coefficientExpectation n θ hθ P) =
      coefficientExpectation n θ hθ (∑ i, MvPolynomial.pderiv i P) := by
  unfold b1Polynomial
  simp only [map_sum, coefficientExpectation_pderiv]

/-- The full translation-derivative/link intertwining, for every symmetric
polynomial and every positive shape on the actual signed strict chamber. -/
lemma b1_intertwining_symmetricPolynomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    b1Expr (n + 1) (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr n θ (b1Expr n (fun y => MvPolynomial.eval y p)) x := by
  obtain ⟨r, hr, _⟩ := exists_elementary_coordinates n p hp
  rw [← hr]
  have hq (z : Fin (n + 1) → ℝ) (hz : StrictMono z) :
      dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y (elementarySubstitution n r)) z =
        MvPolynomial.eval z (coefficientExpectation n θ hθ (rootPolynomialLift n r)) :=
    link_eq_eval_coefficientExpectation n θ hθ r z hz
  have hleft : b1Expr (n + 1)
      (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y (elementarySubstitution n r))) x =
      b1Expr (n + 1) (fun y => MvPolynomial.eval y (coefficientExpectation n θ hθ (rootPolynomialLift n r))) x := by
    unfold b1Expr
    apply Finset.sum_congr rfl
    intro i _
    exact partialExpr_congr_on_isOpen (n + 1) i _ (isOpen_strictChamber (n + 1)) _ _
      (fun z hz => hq z hz) x hx
  rw [hleft, b1Expr_polynomial_eval, b1Polynomial_coefficientExpectation]
  rw [← integral_liftedPolynomial_eq_eval_expectation n θ hθ _ x hx]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => (b1_rootPolynomialLift_residue n r x hx y).symm)

end LaguerreGeneral.Internal
