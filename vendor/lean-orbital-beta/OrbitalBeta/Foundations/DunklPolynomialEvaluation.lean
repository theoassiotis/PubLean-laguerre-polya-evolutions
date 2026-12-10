module

public import OrbitalBeta.Foundations.DunklPolynomial
public import OrbitalBeta.Foundations.PolynomialDifferential

/-! Evaluation of the actual polynomial Dunkl operator as a complex differential
and reflection quotient operator. The quotient formula is restricted explicitly
to coordinates with no collision; the undivided polynomial identity holds at
all complex points. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
/-- The defining polynomial divided-difference identity after complex evaluation.
This identity also holds on the collision hyperplanes. -/
theorem mul_aeval_swapDividedDifference (i j : σ) (p : MvPolynomial σ ℝ)
    (z : σ → ℂ) :
    (z i-z j)*aeval z (swapDividedDifference i j p) =
      aeval z p-aeval (fun k => z (Equiv.swap i j k)) p := by
  have h := congrArg (aeval z) (mul_swapDividedDifference i j p)
  simpa only [map_mul, map_sub, aeval_X, aeval_rename, Function.comp_def] using h

omit [Fintype σ] in
/-- Away from a collision, the actual polynomial quotient equals the ordinary
reflection difference quotient. -/
theorem aeval_swapDividedDifference_of_ne (i j : σ) (p : MvPolynomial σ ℝ)
    (z : σ → ℂ) (hij : z i ≠ z j) :
    aeval z (swapDividedDifference i j p) =
      (aeval z p-aeval (fun k => z (Equiv.swap i j k)) p)/(z i-z j) := by
  apply (eq_div_iff (sub_ne_zero.mpr hij)).mpr
  simpa only [mul_comm] using mul_aeval_swapDividedDifference i j p z

/-- Evaluation of the algebraic partial derivative is the actual complex
Fréchet derivative applied to the coordinate unit vector. -/
theorem fderiv_complexPolynomial_single (p : MvPolynomial σ ℝ) (z : σ → ℂ) (i : σ) :
    fderiv ℂ (fun w : σ → ℂ => aeval w p) z (Pi.single i 1) =
      aeval z (pderiv i p) := by
  rw [(hasFDerivAt_complexPolynomial p z).fderiv, complexPolynomialDifferential_apply]
  simp [Pi.single_apply]

/-- The complex differential/reflection expression away from the collision
hyperplanes. Its agreement with the polynomial operator requires the explicit
noncollision hypothesis below. -/
def dunklOffDiagonal (κ : ℝ) (i : σ) (f : (σ → ℂ) → ℂ) (z : σ → ℂ) : ℂ :=
  fderiv ℂ f z (Pi.single i 1) + (κ : ℂ)*
    ∑ j ∈ Finset.univ.erase i,
      (f z-f (fun k => z (Equiv.swap i j k)))/(z i-z j)

/-- At a point regular for index i, the actual off-diagonal complex Dunkl
operator applied to a polynomial is precisely evaluation of its polynomial
Dunkl operator. No sign condition on the real parameter is needed. -/
theorem dunklOffDiagonal_complexPolynomial (κ : ℝ) (i : σ)
    (p : MvPolynomial σ ℝ) (z : σ → ℂ)
    (hregular : ∀ j, j ≠ i → z i ≠ z j) :
    dunklOffDiagonal κ i (fun w : σ → ℂ => aeval w p) z =
      aeval z (dunklPolynomial κ i p) := by
  rw [dunklOffDiagonal, fderiv_complexPolynomial_single]
  have hquot : (∑ j ∈ Finset.univ.erase i,
      (aeval z p-aeval (fun k => z (Equiv.swap i j k)) p)/(z i-z j)) =
      ∑ j ∈ Finset.univ.erase i, aeval z (swapDividedDifference i j p) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (aeval_swapDividedDifference_of_ne i j p z
      (hregular j (Finset.mem_erase.mp hj).1)).symm
  rw [hquot]
  have hsum : (∑ j ∈ Finset.univ.erase i, aeval z (swapDividedDifference i j p)) =
      ∑ j : σ, aeval z (swapDividedDifference i j p) := by
    simp
  rw [hsum, dunklPolynomial_apply, map_add, map_mul, aeval_C, map_sum]
  rfl

end OrbitalBeta.Foundations
