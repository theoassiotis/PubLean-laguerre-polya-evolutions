module

public import LaguerreGeneral.Internal.PolynomialDiagonalValue
public import LaguerreGeneral.Internal.WeightPairChainRule
public import LaguerreGeneral.Internal.FinitePairCorrection
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Assemble proved coordinate identities into a polynomial correction. Every
coordinate premise is discharged by the explicit elementary source calculations
in the actual-residue application; none is a new premise of a source root. -/
lemma polynomialDiagonal_pair_correction (n N M : ℕ) (θ : ℝ)
    (s : Finset (Fin (n + 1) × Fin (n + 1))) (c : (Fin (n + 1) × Fin (n + 1)) → ℝ)
    (a b d : Fin N → ℝ) (a' b' : Fin M → ℝ)
    (A : Fin n → MvPolynomial (Fin N) ℝ) (B : Fin n → MvPolynomial (Fin M) ℝ)
    (W : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (x : Fin N → ℝ) (y : Fin M → ℝ) (w : Fin (n + 1) → ℝ)
    (hv : ∀ k, MvPolynomial.eval x (A k) = MvPolynomial.eval y (B k))
    (hw : ∀ k, MvPolynomial.eval w (W k) = MvPolynomial.eval y (B k))
    (hd : ∀ k, polynomialDiagonalValue N a b (A k) x -
      polynomialDiagonalValue M a' b' (B k) y - polynomialDiagonalValue N (fun _ => 0) d (A k) x =
      -(∑ α ∈ s, c α * MvPolynomial.eval w (dirichletPairSecondOrderPolynomial n θ α.1 α.2 (W k))))
    (hc : ∀ k l,
      (∑ i : Fin M, a' i * MvPolynomial.eval y (MvPolynomial.pderiv i (B k)) *
        MvPolynomial.eval y (MvPolynomial.pderiv i (B l))) =
      (∑ i : Fin N, a i * MvPolynomial.eval x (MvPolynomial.pderiv i (A k)) *
        MvPolynomial.eval x (MvPolynomial.pderiv i (A l))) +
      ∑ α ∈ s, c α * (w α.1 * w α.2 *
        MvPolynomial.eval w (weightPairDerivative n α.1 α.2 (W k)) *
          MvPolynomial.eval w (weightPairDerivative n α.1 α.2 (W l))))
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialDiagonalValue N a b (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A p) x -
      polynomialDiagonalValue M a' b' (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) B p) y -
      polynomialDiagonalValue N (fun _ => 0) d
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A p) x =
      -(∑ α ∈ s, c α * MvPolynomial.eval w (dirichletPairSecondOrderPolynomial n θ α.1 α.2
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) W p))) := by
  have h := finite_pair_correction n s
    (fun k => polynomialDiagonalValue N a b (A k) x)
    (fun k => polynomialDiagonalValue M a' b' (B k) y)
    (fun k => polynomialDiagonalValue N (fun _ => 0) d (A k) x)
    (fun k => MvPolynomial.eval (fun k => MvPolynomial.eval y (B k)) (MvPolynomial.pderiv k p))
    (fun k l => ∑ i : Fin N, a i * MvPolynomial.eval x (MvPolynomial.pderiv i (A k)) *
      MvPolynomial.eval x (MvPolynomial.pderiv i (A l)))
    (fun k l => ∑ i : Fin M, a' i * MvPolynomial.eval y (MvPolynomial.pderiv i (B k)) *
      MvPolynomial.eval y (MvPolynomial.pderiv i (B l)))
    (fun k l => MvPolynomial.eval (fun k => MvPolynomial.eval y (B k))
      (MvPolynomial.pderiv l (MvPolynomial.pderiv k p))) c
    (fun α k => MvPolynomial.eval w (dirichletPairSecondOrderPolynomial n θ α.1 α.2 (W k)))
    (fun α k l => w α.1 * w α.2 * MvPolynomial.eval w (weightPairDerivative n α.1 α.2 (W k)) *
      MvPolynomial.eval w (weightPairDerivative n α.1 α.2 (W l))) hd hc
  rw [polynomialDiagonalValue_substitution, polynomialDiagonalValue_substitution,
    polynomialDiagonalValue_firstOrder_substitution]
  simp_rw [hv]
  have hp (α : Fin (n + 1) × Fin (n + 1)) :
      MvPolynomial.eval w (dirichletPairSecondOrderPolynomial n θ α.1 α.2
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) W p)) =
      (∑ k : Fin n, MvPolynomial.eval w (dirichletPairSecondOrderPolynomial n θ α.1 α.2 (W k)) *
        MvPolynomial.eval (fun k => MvPolynomial.eval y (B k)) (MvPolynomial.pderiv k p)) +
      ∑ k : Fin n, ∑ l : Fin n,
        (w α.1 * w α.2 * MvPolynomial.eval w (weightPairDerivative n α.1 α.2 (W k)) *
          MvPolynomial.eval w (weightPairDerivative n α.1 α.2 (W l))) *
          MvPolynomial.eval (fun k => MvPolynomial.eval y (B k))
            (MvPolynomial.pderiv l (MvPolynomial.pderiv k p)) := by
    rw [eval_dirichletPairSecondOrder_substitution]
    simp_rw [hw]
    simp only [Finset.mul_sum, mul_assoc]
  simp_rw [hp]
  exact h

end LaguerreGeneral.Internal
