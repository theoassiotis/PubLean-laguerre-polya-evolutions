module

public import LaguerreEvolution.Internal.VectorItoDerivatives
public import LaguerreGeneral.Internal.PolynomialCalculus
public import LaguerreGeneral.Internal.ResidueJacobian
import Mathlib.Tactic

/-! The actual Fréchet jets of polynomial evaluation agree with formal partials. -/

public section

namespace LaguerreGeneral.Internal

lemma polynomial_eval_contDiff (n : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (k : WithTop ℕ∞) : ContDiff ℝ k (fun x => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

lemma vectorPartial_polynomial_eval (n : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (i : Fin n) (x : Fin n → ℝ) :
    vectorPartial (fun y => MvPolynomial.eval y p) i x = MvPolynomial.eval x (MvPolynomial.pderiv i p) := by
  rw [vectorPartial, ← partialExpr_eq_fderiv_single n _ x
    ((polynomial_eval_contDiff n p 1).differentiable (by norm_num)).differentiableAt]
  exact partialExpr_polynomial_eval n i p x

lemma vectorSecondPartial_eq_iterated (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (i j : Fin n) (x : Fin n → ℝ) :
    vectorSecondPartial f i j x = vectorPartial (vectorPartial f j) i x := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h := ((hd.differentiable (by norm_num)).differentiableAt.hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single j (1 : ℝ)) x)).fderiv
  change _ = (fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x) (Pi.single i 1)
  rw [h]
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
    ContinuousLinearMap.flip_apply, zero_add, vectorSecondPartial]

lemma vectorSecondPartial_polynomial_eval (n : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (i j : Fin n) (x : Fin n → ℝ) :
    vectorSecondPartial (fun y => MvPolynomial.eval y p) i j x =
      MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j p)) := by
  rw [vectorSecondPartial_eq_iterated n _ (polynomial_eval_contDiff n p 2)]
  have he : vectorPartial (fun y => MvPolynomial.eval y p) j =
      fun y => MvPolynomial.eval y (MvPolynomial.pderiv j p) :=
    funext (vectorPartial_polynomial_eval n p j)
  rw [he, vectorPartial_polynomial_eval]

end LaguerreGeneral.Internal
