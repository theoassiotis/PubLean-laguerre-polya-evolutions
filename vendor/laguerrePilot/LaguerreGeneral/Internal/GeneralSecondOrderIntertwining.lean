module

public import LaguerreGeneral.Internal.RootPolynomialPairCorrection
public import LaguerreGeneral.Internal.TwoOneKernelPolynomial
public import LaguerreGeneral.Internal.CoefficientOperatorIntegral
public import LaguerreGeneral.Internal.GeneratorResiduals
public import LaguerreGeneral.Internal.ChamberCalculus
public import LaguerreGeneral.Internal.ResidueSecondOrder
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial MeasureTheory

namespace LaguerreGeneral.Internal

/-- Every finite real linear combination of actual residue pair divergences has zero integral. -/
lemma integral_residue_pair_sum_zero (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (P : MvPolynomial (Fin (n + 1)) ℝ)
    (c : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (∫ y, ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
      c i j * MvPolynomial.eval (residueWeightExpr n x y)
        (dirichletPairSecondOrderPolynomial n θ i j P) ∂dixonAndersonMeasureExpr n θ x) = 0 := by
  let T : MvPolynomial (Fin (n + 1)) ℝ := ∑ i : Fin (n + 1),
    ∑ j ∈ Finset.univ.filter (fun j => i < j),
      MvPolynomial.C (c i j) * dirichletPairSecondOrderPolynomial n θ i j P
  have hT (y : Fin n → ℝ) :
      (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        c i j * MvPolynomial.eval (residueWeightExpr n x y)
          (dirichletPairSecondOrderPolynomial n θ i j P)) = MvPolynomial.eval (residueWeightExpr n x y) T := by
    simp only [T, map_sum, map_mul, MvPolynomial.eval_C]
  simp_rw [hT]
  rw [integral_residuePolynomial_eq_expectation n θ hθ x hx]
  simp only [T, map_sum, MvPolynomial.C_mul', map_smul,
    simplexPolynomialExpectation_pairSecondOrder, smul_zero, Finset.sum_const_zero]

/-- Both actual shifted second-order link errors vanish for every symmetric
polynomial in every finite dimension and every positive shape. -/
lemma symmetricPolynomial_link_errors_zero (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    b2LinkError n θ p x = 0 ∧ jackLinkError n θ p x = 0 := by
  obtain ⟨r, hr, _⟩ := exists_elementary_coordinates n p hp
  let P := rootPolynomialLift n r
  let Q := coefficientExpectation n θ hθ P
  have hq (z : Fin (n + 1) → ℝ) (hz : StrictMono z) :
      dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) z = MvPolynomial.eval z Q := by
    rw [← hr]
    exact link_eq_eval_coefficientExpectation n θ hθ r z hz
  obtain ⟨hc1, hc2, hc3, hcD⟩ := operator_components_congr_on_isOpen (n + 1) θ _
    (isOpen_strictChamber (n + 1)) (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p))
    (fun z => MvPolynomial.eval z Q) (fun z hz => hq z hz) x hx
  obtain ⟨hi1, hi2, hi3, hiD⟩ := integrable_specialized_operator_components n θ hθ x hx P
  obtain ⟨_, hl2, _, hlD⟩ := operator_components_polynomial_integrable n θ hθ p hp x hx
  have hI1 := integral_specialized_b1 n θ hθ x hx P
  have hI2 := integral_specialized_b2 n θ hθ x hx P
  have hI3 := integral_specialized_b3 n θ hθ x hx P
  have hID := integral_specialized_jackDifferential n θ hθ x hx P
  constructor
  · have hz : (∫ y,
        b2Expr (n + 1) θ (fun z => MvPolynomial.eval z
            (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)) x -
          b2Expr n θ (fun z => MvPolynomial.eval z p) y -
          θ * b1Expr (n + 1) (fun z => MvPolynomial.eval z
            (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)) x
          ∂dixonAndersonMeasureExpr n θ x) = 0 := by
      calc
        _ = ∫ y, -(∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (x i + x j) / (x i - x j) ^ 2 * MvPolynomial.eval (residueWeightExpr n x y)
              (dirichletPairSecondOrderPolynomial n θ i j
                (MvPolynomial.eval (fun a => MvPolynomial.C (x a)) P)))
              ∂dixonAndersonMeasureExpr n θ x := by
          apply integral_congr_ae
          filter_upwards [dixonAndersonMeasureExpr_ae_injective n θ x hx] with y hy
          simpa only [hr, MvPolynomial.eval₂_eq_eval_map, P] using
            rootPolynomial_pair_correction_one n θ r x hx y hy
        _ = 0 := by
          rw [integral_neg, integral_residue_pair_sum_zero n θ hθ x hx, neg_zero]
    have hs1 := integral_sub hi2 hl2
    have hs2 := integral_sub (hi2.sub hl2) (hi1.const_mul (θ))
    simp only [Pi.sub_apply] at hs1 hs2
    rw [hs2, hs1, integral_const_mul, hI2, hI1] at hz
    change b2Expr (n + 1) θ (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x -
      (∫ y, b2Expr n θ (fun z => MvPolynomial.eval z p) y ∂dixonAndersonMeasureExpr n θ x) -
      θ * b1Expr (n + 1) (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x = 0
    rw [hc2, hc1]
    exact hz
  · have hz : (∫ y,
        jackDifferentialExpr (n + 1) θ (fun z => MvPolynomial.eval z
            (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)) x -
          jackDifferentialExpr n θ (fun z => MvPolynomial.eval z p) y -
          2 * θ * b3Expr (n + 1) (fun z => MvPolynomial.eval z
            (MvPolynomial.map (MvPolynomial.eval (residueWeightExpr n x y)) P)) x
          ∂dixonAndersonMeasureExpr n θ x) = 0 := by
      calc
        _ = ∫ y, -(∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (2 * x i * x j) / (x i - x j) ^ 2 * MvPolynomial.eval (residueWeightExpr n x y)
              (dirichletPairSecondOrderPolynomial n θ i j
                (MvPolynomial.eval (fun a => MvPolynomial.C (x a)) P)))
              ∂dixonAndersonMeasureExpr n θ x := by
          apply integral_congr_ae
          filter_upwards [dixonAndersonMeasureExpr_ae_injective n θ x hx] with y hy
          simpa only [hr, MvPolynomial.eval₂_eq_eval_map, P] using
            rootPolynomial_pair_correction_two n θ r x hx y hy
        _ = 0 := by
          rw [integral_neg, integral_residue_pair_sum_zero n θ hθ x hx, neg_zero]
    have hs1 := integral_sub hiD hlD
    have hs2 := integral_sub (hiD.sub hlD) (hi3.const_mul (2 * θ))
    simp only [Pi.sub_apply] at hs1 hs2
    rw [hs2, hs1, integral_const_mul, hID, hI3] at hz
    change jackDifferentialExpr (n + 1) θ (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x -
      (∫ y, jackDifferentialExpr n θ (fun z => MvPolynomial.eval z p) y ∂dixonAndersonMeasureExpr n θ x) -
      2 * θ * b3Expr (n + 1) (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x = 0
    rw [hcD, hc3]
    exact hz

/-- The general Laguerre generator identity, on the signed strict chamber for every positive shape. -/
lemma laguerre_intertwining_symmetricPolynomial_of_pos (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (d : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    laguerreGeneratorExpr (n + 1) (d - 2) θ (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr n θ (laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p)) x := by
  have h := laguerre_intertwining_residual n θ hθ d p hp x hx
  rw [(symmetricPolynomial_link_errors_zero n θ hθ p hp x hx).1, mul_zero] at h
  exact sub_eq_zero.mp h

/-- The general Jacobi generator identity under the same signed algebraic conditions. -/
lemma jacobi_intertwining_symmetricPolynomial_of_pos (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (a b : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    jacobiGeneratorExpr (n + 1) (a - 1) (b - 1) θ
        (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr n θ (jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p)) x := by
  have h := jacobi_intertwining_residual n θ hθ a b p hp x hx
  obtain ⟨hB, hD⟩ := symmetricPolynomial_link_errors_zero n θ hθ p hp x hx
  rw [hB, hD, mul_zero, sub_zero] at h
  exact sub_eq_zero.mp h

end LaguerreGeneral.Internal
