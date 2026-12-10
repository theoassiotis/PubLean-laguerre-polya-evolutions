module

public import LaguerreGeneral.Internal.TwoOneKernelPolynomial
public import LaguerreGeneral.Internal.GeneratorResiduals
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial MeasureTheory

namespace LaguerreGeneral.Internal

lemma isSymmetric_fin_one (p : MvPolynomial (Fin 1) ℝ) : p.IsSymmetric := by
  intro e
  have h : (e : Fin 1 → Fin 1) = id := by
    funext i
    exact Subsingleton.elim _ _
  simp only [h, MvPolynomial.rename_id, AlgHom.id_apply]

lemma b2_twoOne_residue_correction (θ : ℝ) (x : Fin 2 → ℝ) (hx : StrictMono x)
    (p : MvPolynomial (Fin 1) ℝ) (y : Fin 1 → ℝ) :
    b2Expr 2 θ (fun z => MvPolynomial.eval z (twoOnePolynomialLift (residueWeightExpr 1 x y) p)) x -
      b2Expr 1 θ (fun z => MvPolynomial.eval z p) y -
      θ * b1Expr 2 (fun z => MvPolynomial.eval z (twoOnePolynomialLift (residueWeightExpr 1 x y) p)) x =
        -((x 0 + x 1) / (x 0 - x 1) ^ 2) * MvPolynomial.eval (residueWeightExpr 1 x y)
          (dirichletPairSecondOrderPolynomial 1 θ 0 1 (twoOnePolynomialLift x p)) := by
  have hgap : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx (show (0 : Fin 2) < 1 by decide)).ne
  have h := b2_twoOne_pair_correction θ (residueWeightExpr 1 x y) x hgap
    (twoOne_residue_weights_sum x hx y) p
  have hy : (fun _ : Fin 1 => residueWeightExpr 1 x y 0 * x 1 + residueWeightExpr 1 x y 1 * x 0) = y := by
    funext i
    fin_cases i
    exact twoOne_residue_weighted_root x hx y
  rwa [hy] at h

lemma jackDifferential_twoOne_residue_correction (θ : ℝ) (x : Fin 2 → ℝ) (hx : StrictMono x)
    (p : MvPolynomial (Fin 1) ℝ) (y : Fin 1 → ℝ) :
    jackDifferentialExpr 2 θ (fun z => MvPolynomial.eval z (twoOnePolynomialLift (residueWeightExpr 1 x y) p)) x -
      jackDifferentialExpr 1 θ (fun z => MvPolynomial.eval z p) y -
      2 * θ * b3Expr 2 (fun z => MvPolynomial.eval z (twoOnePolynomialLift (residueWeightExpr 1 x y) p)) x =
        -(2 * x 0 * x 1 / (x 0 - x 1) ^ 2) * MvPolynomial.eval (residueWeightExpr 1 x y)
          (dirichletPairSecondOrderPolynomial 1 θ 0 1 (twoOnePolynomialLift x p)) := by
  have hgap : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx (show (0 : Fin 2) < 1 by decide)).ne
  have h := jackDifferential_twoOne_pair_correction θ (residueWeightExpr 1 x y) x hgap p
  have hy : (fun _ : Fin 1 => residueWeightExpr 1 x y 0 * x 1 + residueWeightExpr 1 x y 1 * x 0) = y := by
    funext i
    fin_cases i
    exact twoOne_residue_weighted_root x hx y
  rwa [hy] at h

/-- The two actual shifted second-order errors vanish for every one-variable polynomial. -/
lemma twoOne_link_errors_zero (θ : ℝ) (hθ : 0 < θ) (p : MvPolynomial (Fin 1) ℝ)
    (x : Fin 2 → ℝ) (hx : StrictMono x) :
    b2LinkError 1 θ p x = 0 ∧ jackLinkError 1 θ p x = 0 := by
  let P := twoOneNestedPolynomialLift p
  let Q := coefficientExpectation 1 θ hθ P
  have hq (z : Fin 2 → ℝ) (hz : StrictMono z) :
      dixonAndersonLinkExpr 1 θ (fun y => MvPolynomial.eval y p) z = MvPolynomial.eval z Q :=
    link_eq_eval_twoOneNestedExpectation θ hθ p z hz
  obtain ⟨hc1, hc2, hc3, hcD⟩ := operator_components_congr_on_isOpen 2 θ _ (isOpen_strictChamber 2)
    (dixonAndersonLinkExpr 1 θ (fun y => MvPolynomial.eval y p))
    (fun z => MvPolynomial.eval z Q) (fun z hz => hq z hz) x hx
  have hi := integrable_specialized_operator_components 1 θ hθ x hx P
  dsimp only [P] at hi
  simp only [Nat.reduceAdd, map_twoOneNestedPolynomialLift] at hi
  obtain ⟨hi1, hi2, hi3, hiD⟩ := hi
  obtain ⟨_, hl2, _, hlD⟩ := operator_components_polynomial_integrable 1 θ hθ p (isSymmetric_fin_one p) x hx
  have hI1 := integral_specialized_b1 1 θ hθ x hx P
  have hI2 := integral_specialized_b2 1 θ hθ x hx P
  have hI3 := integral_specialized_b3 1 θ hθ x hx P
  have hID := integral_specialized_jackDifferential 1 θ hθ x hx P
  simp only [P, Nat.reduceAdd, map_twoOneNestedPolynomialLift] at hI1 hI2 hI3 hID
  have hpair : (∫ y, MvPolynomial.eval (residueWeightExpr 1 x y)
      (dirichletPairSecondOrderPolynomial 1 θ 0 1 (twoOnePolynomialLift x p))
        ∂dixonAndersonMeasureExpr 1 θ x) = 0 := by
    rw [integral_residuePolynomial_eq_expectation 1 θ hθ x hx,
      simplexPolynomialExpectation_pairSecondOrder]
  constructor
  · have hz : (∫ y,
        b2Expr 2 θ (fun z => MvPolynomial.eval z (twoOnePolynomialLift (residueWeightExpr 1 x y) p)) x -
          b2Expr 1 θ (fun z => MvPolynomial.eval z p) y -
          θ * b1Expr 2 (fun z => MvPolynomial.eval z (twoOnePolynomialLift (residueWeightExpr 1 x y) p)) x
          ∂dixonAndersonMeasureExpr 1 θ x) = 0 := by
      calc
        _ = ∫ y, -((x 0 + x 1) / (x 0 - x 1) ^ 2) * MvPolynomial.eval (residueWeightExpr 1 x y)
            (dirichletPairSecondOrderPolynomial 1 θ 0 1 (twoOnePolynomialLift x p))
              ∂dixonAndersonMeasureExpr 1 θ x :=
          integral_congr_ae (Filter.Eventually.of_forall (fun y => b2_twoOne_residue_correction θ x hx p y))
        _ = 0 := by rw [integral_const_mul, hpair, mul_zero]
    have hs1 := integral_sub hi2 hl2
    have hs2 := integral_sub (hi2.sub hl2) (hi1.const_mul θ)
    simp only [Pi.sub_apply] at hs1 hs2
    rw [hs2, hs1, integral_const_mul, hI2, hI1] at hz
    change b2Expr 2 θ (dixonAndersonLinkExpr 1 θ (fun y => MvPolynomial.eval y p)) x -
      (∫ y, b2Expr 1 θ (fun z => MvPolynomial.eval z p) y ∂dixonAndersonMeasureExpr 1 θ x) -
      θ * b1Expr 2 (dixonAndersonLinkExpr 1 θ (fun y => MvPolynomial.eval y p)) x = 0
    rw [hc2, hc1]
    exact hz
  · have hz : (∫ y,
        jackDifferentialExpr 2 θ (fun z => MvPolynomial.eval z (twoOnePolynomialLift (residueWeightExpr 1 x y) p)) x -
          jackDifferentialExpr 1 θ (fun z => MvPolynomial.eval z p) y -
          2 * θ * b3Expr 2 (fun z => MvPolynomial.eval z (twoOnePolynomialLift (residueWeightExpr 1 x y) p)) x
          ∂dixonAndersonMeasureExpr 1 θ x) = 0 := by
      calc
        _ = ∫ y, -(2 * x 0 * x 1 / (x 0 - x 1) ^ 2) * MvPolynomial.eval (residueWeightExpr 1 x y)
            (dirichletPairSecondOrderPolynomial 1 θ 0 1 (twoOnePolynomialLift x p))
              ∂dixonAndersonMeasureExpr 1 θ x :=
          integral_congr_ae (Filter.Eventually.of_forall (fun y => jackDifferential_twoOne_residue_correction θ x hx p y))
        _ = 0 := by rw [integral_const_mul, hpair, mul_zero]
    have hs1 := integral_sub hiD hlD
    have hs2 := integral_sub (hiD.sub hlD) (hi3.const_mul (2 * θ))
    simp only [Pi.sub_apply] at hs1 hs2
    rw [hs2, hs1, integral_const_mul, hID, hI3] at hz
    change jackDifferentialExpr 2 θ (dixonAndersonLinkExpr 1 θ (fun y => MvPolynomial.eval y p)) x -
      (∫ y, jackDifferentialExpr 1 θ (fun z => MvPolynomial.eval z p) y ∂dixonAndersonMeasureExpr 1 θ x) -
      2 * θ * b3Expr 2 (dixonAndersonLinkExpr 1 θ (fun y => MvPolynomial.eval y p)) x = 0
    rw [hcD, hc3]
    exact hz

/-- Full two-to-one Laguerre generator intertwining for every polynomial. -/
lemma laguerre_intertwining_twoOne_polynomial (θ : ℝ) (hθ : 0 < θ) (d : ℝ)
    (p : MvPolynomial (Fin 1) ℝ) (x : Fin 2 → ℝ) (hx : StrictMono x) :
    laguerreGeneratorExpr 2 (d - 2) θ (dixonAndersonLinkExpr 1 θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr 1 θ (laguerreGeneratorExpr 1 d θ (fun y => MvPolynomial.eval y p)) x := by
  have h := laguerre_intertwining_residual 1 θ hθ d p (isSymmetric_fin_one p) x hx
  rw [(twoOne_link_errors_zero θ hθ p x hx).1, mul_zero] at h
  exact sub_eq_zero.mp h

/-- Full two-to-one Jacobi generator intertwining for every polynomial. -/
lemma jacobi_intertwining_twoOne_polynomial (θ : ℝ) (hθ : 0 < θ) (a b : ℝ)
    (p : MvPolynomial (Fin 1) ℝ) (x : Fin 2 → ℝ) (hx : StrictMono x) :
    jacobiGeneratorExpr 2 (a - 1) (b - 1) θ (dixonAndersonLinkExpr 1 θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr 1 θ (jacobiGeneratorExpr 1 a b θ (fun y => MvPolynomial.eval y p)) x := by
  have h := jacobi_intertwining_residual 1 θ hθ a b p (isSymmetric_fin_one p) x hx
  rw [(twoOne_link_errors_zero θ hθ p x hx).1, (twoOne_link_errors_zero θ hθ p x hx).2,
    mul_zero, sub_zero] at h
  exact sub_eq_zero.mp h

end LaguerreGeneral.Internal
