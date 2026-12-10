module

public import OrbitalBeta.Foundations.DunklPairingSymmetry
public import OrbitalBeta.Foundations.DunklHomogeneousTaylor

/-! Self-duality of the actual finite Dunkl Taylor polynomials and their exact
homogeneous terms. These are finite polynomial identities, with no convergence
or analytic kernel identification asserted. -/
@[expose] public section
noncomputable section
open MvPolynomial
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Evaluation of an actual homogeneous Dunkl Taylor term is symmetric in its
two real arguments. -/
theorem dunklHomogeneousTaylor_eval_swap (κ : ℝ) (hκ : 0 ≤ κ)
    (a b : σ → ℝ) (n : ℕ) :
    eval b (dunklHomogeneousTaylor κ hκ a n) =
      eval a (dunklHomogeneousTaylor κ hκ b n) := by
  calc
    _ = dunklPairing κ (dunklHomogeneousTaylor κ hκ a n)
        (dunklHomogeneousTaylor κ hκ b n) :=
      (dunklPairing_dunklHomogeneousTaylor κ hκ b n _
        (dunklHomogeneousTaylor_isHomogeneous κ hκ a n)).symm
    _ = dunklPairing κ (dunklHomogeneousTaylor κ hκ b n)
        (dunklHomogeneousTaylor κ hκ a n) := dunklPairing_symm κ _ _
    _ = _ := dunklPairing_dunklHomogeneousTaylor κ hκ a n _
      (dunklHomogeneousTaylor_isHomogeneous κ hκ b n)

/-- Every actual finite-degree Dunkl Taylor representer is self-dual under evaluation. -/
theorem dunklTaylorPolynomial_eval_swap (κ : ℝ) (hκ : 0 ≤ κ)
    (a b : σ → ℝ) (n : ℕ) :
    eval b (dunklTaylorPolynomial κ hκ a n) =
      eval a (dunklTaylorPolynomial κ hκ b n) := by
  calc
    _ = dunklPairing κ (dunklTaylorPolynomial κ hκ a n)
        (dunklTaylorPolynomial κ hκ b n) :=
      (dunklPairing_dunklTaylorPolynomial κ hκ b n _
        (dunklTaylorPolynomial_totalDegree_le κ hκ a n)).symm
    _ = dunklPairing κ (dunklTaylorPolynomial κ hκ b n)
        (dunklTaylorPolynomial κ hκ a n) := dunklPairing_symm κ _ _
    _ = _ := dunklPairing_dunklTaylorPolynomial κ hκ a n _
      (dunklTaylorPolynomial_totalDegree_le κ hκ b n)

end OrbitalBeta.Foundations
