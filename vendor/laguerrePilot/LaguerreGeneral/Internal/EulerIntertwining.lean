module

public import LaguerreGeneral.Internal.DirichletStein
public import LaguerreGeneral.Internal.ChamberCalculus
public import LaguerreGeneral.Internal.PolynomialConstruction
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Euler differentiation in elementary coordinates assigns weight i+1 to the ith generator. -/
noncomputable def weightedEulerPolynomial (n : ℕ) (r : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, (i.val + 1) • (MvPolynomial.X i * MvPolynomial.pderiv i r)

lemma weightedEulerPolynomial_add (n : ℕ) (r s : MvPolynomial (Fin n) ℝ) :
    weightedEulerPolynomial n (r + s) = weightedEulerPolynomial n r + weightedEulerPolynomial n s := by
  unfold weightedEulerPolynomial
  simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib]

lemma weightedEulerPolynomial_monomial (n : ℕ) (d : Fin n →₀ ℕ) (c : ℝ) :
    weightedEulerPolynomial n (MvPolynomial.monomial d c) =
      (Finsupp.weight (fun i : Fin n => i.val + 1) d) • MvPolynomial.monomial d c :=
  (MvPolynomial.isWeightedHomogeneous_monomial (fun i : Fin n => i.val + 1) d c rfl).sum_weight_X_mul_pderiv

/-- The already constructed actual link polynomial, as a linear map on elementary coordinates. -/
noncomputable def elementaryLinkPolynomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin (n + 1)) ℝ :=
  (coefficientExpectation n θ hθ).comp (rootPolynomialLift n).toLinearMap

lemma coefficientExpectation_isHomogeneous (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) (k : ℕ)
    (hP : P.IsHomogeneous k) : (coefficientExpectation n θ hθ P).IsHomogeneous k := by
  intro d hd
  apply hP
  intro hz
  rw [coefficientExpectation_coeff, hz, map_zero] at hd
  exact hd rfl

lemma eulerPolynomial_elementarySubstitution (n : ℕ) (r : MvPolynomial (Fin n) ℝ) :
    eulerPolynomial n (elementarySubstitution n r) =
      elementarySubstitution n (weightedEulerPolynomial n r) := by
  induction r using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [weightedEulerPolynomial_monomial, map_nsmul]
    exact (elementarySubstitution_monomial_isHomogeneous n d c).sum_X_mul_pderiv
  | add r s hr hs =>
    simp only [map_add, eulerPolynomial_add, weightedEulerPolynomial_add, hr, hs]

lemma eulerPolynomial_elementaryLinkPolynomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (r : MvPolynomial (Fin n) ℝ) :
    eulerPolynomial (n + 1) (elementaryLinkPolynomial n θ hθ r) =
      elementaryLinkPolynomial n θ hθ (weightedEulerPolynomial n r) := by
  induction r using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [weightedEulerPolynomial_monomial, map_nsmul]
    exact (coefficientExpectation_isHomogeneous n θ hθ _ _
      (rootPolynomialLift_monomial_isHomogeneous n d c)).sum_X_mul_pderiv
  | add r s hr hs =>
    simp only [map_add, eulerPolynomial_add, weightedEulerPolynomial_add, hr, hs]

/-- The full Euler/link intertwining for every symmetric polynomial, on the
actual signed strict chamber and for every positive shape parameter. -/
lemma b3_intertwining_symmetricPolynomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    b3Expr (n + 1) (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr n θ (b3Expr n (fun y => MvPolynomial.eval y p)) x := by
  obtain ⟨r, hr, _⟩ := exists_elementary_coordinates n p hp
  rw [← hr]
  have hq (z : Fin (n + 1) → ℝ) (hz : StrictMono z) :
      dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y (elementarySubstitution n r)) z =
        MvPolynomial.eval z (elementaryLinkPolynomial n θ hθ r) :=
    link_eq_eval_coefficientExpectation n θ hθ r z hz
  have hleft : b3Expr (n + 1)
      (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y (elementarySubstitution n r))) x =
      b3Expr (n + 1) (fun y => MvPolynomial.eval y (elementaryLinkPolynomial n θ hθ r)) x := by
    unfold b3Expr
    apply Finset.sum_congr rfl
    intro i _
    rw [partialExpr_congr_on_isOpen (n + 1) i _ (isOpen_strictChamber (n + 1)) _ _
      (fun z hz => hq z hz) x hx]
  have hright : b3Expr n (fun y => MvPolynomial.eval y (elementarySubstitution n r)) =
      fun y => MvPolynomial.eval y (elementarySubstitution n (weightedEulerPolynomial n r)) := by
    funext y
    rw [b3Expr_polynomial_eval, eulerPolynomial_elementarySubstitution]
  rw [hleft, b3Expr_polynomial_eval, eulerPolynomial_elementaryLinkPolynomial, hright,
    link_eq_eval_coefficientExpectation n θ hθ (weightedEulerPolynomial n r) x hx]
  rfl

end LaguerreGeneral.Internal
