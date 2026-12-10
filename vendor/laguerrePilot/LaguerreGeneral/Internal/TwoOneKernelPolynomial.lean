module

public import LaguerreGeneral.Internal.TwoOnePairCorrection
public import LaguerreGeneral.Internal.CoefficientOperatorIntegral
public import LaguerreGeneral.Internal.ChamberCalculus
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open MvPolynomial MeasureTheory

namespace LaguerreGeneral.Internal

/-- The weighted-root substitution as an upper polynomial with full-weight polynomial coefficients. -/
noncomputable def twoOneNestedPolynomialLift (p : MvPolynomial (Fin 1) ℝ) :
    MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ))
    (fun _ : Fin 1 => MvPolynomial.C (MvPolynomial.X 0) * MvPolynomial.X 1 +
      MvPolynomial.C (MvPolynomial.X 1) * MvPolynomial.X 0) p

lemma map_twoOneNestedPolynomialLift (w : Fin 2 → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    MvPolynomial.map (MvPolynomial.eval w) (twoOneNestedPolynomialLift p) =
      twoOnePolynomialLift w p := by
  rw [twoOneNestedPolynomialLift, MvPolynomial.map_eval₂Hom, twoOnePolynomialLift]
  have h : (MvPolynomial.map (σ := Fin 2) (MvPolynomial.eval w)).comp
      (MvPolynomial.C.comp (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) =
        MvPolynomial.C.comp (RingHom.id ℝ) := by
    ext c
    simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C, RingHom.id_apply]
  rw [h]
  have hA : (fun _ : Fin 1 => MvPolynomial.map (MvPolynomial.eval w)
      (MvPolynomial.C (MvPolynomial.X (0 : Fin 2)) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) * MvPolynomial.X (0 : Fin 2))) =
      (fun _ : Fin 1 => MvPolynomial.C (w 0) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C (w 1) * MvPolynomial.X (0 : Fin 2)) := by
    funext i
    simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_X]
  rw [hA]

lemma twoOne_residue_weighted_root (x : Fin 2 → ℝ) (hx : StrictMono x) (y : Fin 1 → ℝ) :
    residueWeightExpr 1 x y 0 * x 1 + residueWeightExpr 1 x y 1 * x 0 = y 0 := by
  have hgap : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx (show (0 : Fin 2) < 1 by decide)).ne
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [residueWeightExpr_eq_prod, Fin.prod_univ_succ, Fin.prod_univ_zero,
    mul_one, h0, h1, Finset.prod_singleton]
  rw [show x 1 - x 0 = -(x 0 - x 1) by ring]
  field_simp [hgap]
  ring

/-- At actual residue weights the lifted polynomial is exactly the lower polynomial. -/
lemma eval_twoOneNestedPolynomialLift_residue (x : Fin 2 → ℝ) (hx : StrictMono x)
    (p : MvPolynomial (Fin 1) ℝ) (y : Fin 1 → ℝ) :
    MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr 1 x y)) x
        (twoOneNestedPolynomialLift p) = MvPolynomial.eval y p := by
  rw [MvPolynomial.eval₂_eq_eval_map, map_twoOneNestedPolynomialLift,
    eval_twoOnePolynomialLift, twoOne_residue_weighted_root x hx y]
  have hy : (fun _ : Fin 1 => y 0) = y := by
    funext i
    fin_cases i
    rfl
  rw [hy]

/-- The actual source link is the explicitly constructed expected upper polynomial. -/
lemma link_eq_eval_twoOneNestedExpectation (θ : ℝ) (hθ : 0 < θ)
    (p : MvPolynomial (Fin 1) ℝ) (x : Fin 2 → ℝ) (hx : StrictMono x) :
    dixonAndersonLinkExpr 1 θ (fun y => MvPolynomial.eval y p) x =
      MvPolynomial.eval x (coefficientExpectation 1 θ hθ (twoOneNestedPolynomialLift p)) := by
  rw [← integral_liftedPolynomial_eq_eval_expectation 1 θ hθ _ x hx]
  unfold dixonAndersonLinkExpr
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => (eval_twoOneNestedPolynomialLift_residue x hx p y).symm)

lemma twoOne_residue_weights_sum (x : Fin 2 → ℝ) (hx : StrictMono x) (y : Fin 1 → ℝ) :
    residueWeightExpr 1 x y 0 + residueWeightExpr 1 x y 1 = 1 := by
  have hindex : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := by decide
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hindex] using
    residueWeightExpr_sum 1 x hx y

lemma operator_components_congr_on_isOpen (n : ℕ) (θ : ℝ) (s : Set (Fin n → ℝ))
    (hs : IsOpen s) (f g : (Fin n → ℝ) → ℝ) (hfg : Set.EqOn f g s)
    (x : Fin n → ℝ) (hx : x ∈ s) :
    b1Expr n f x = b1Expr n g x ∧ b2Expr n θ f x = b2Expr n θ g x ∧
      b3Expr n f x = b3Expr n g x ∧ jackDifferentialExpr n θ f x = jackDifferentialExpr n θ g x := by
  have hfirst (i : Fin n) := partialExpr_congr_on_isOpen n i s hs f g hfg x hx
  have hsecond (i : Fin n) := secondPartialExpr_congr_on_isOpen n i i s hs f g hfg x hx
  simp only [b1Expr, b2Expr, b3Expr, jackDifferentialExpr, hfirst, hsecond, and_self]

end LaguerreGeneral.Internal
