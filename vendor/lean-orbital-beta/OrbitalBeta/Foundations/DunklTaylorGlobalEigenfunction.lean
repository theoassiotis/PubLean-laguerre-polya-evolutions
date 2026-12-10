module

public import OrbitalBeta.Foundations.DunklDividedDifferenceIntegral
public import OrbitalBeta.Foundations.DunklTaylorDerivativeContinuity
public import OrbitalBeta.Foundations.DunklTaylorEigenfunction
public import OrbitalBeta.Foundations.DunklRegularLocus

/-! A genuine integral extension of the complex Dunkl operator to every
collision point. The actual constructed Taylor sum satisfies its joint
eigen-equations everywhere. No Bessel/orbital identification is asserted. -/
@[expose] public section
noncomputable section
open MvPolynomial Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def dunklAnalytic (κ : ℝ) (i : σ) (f : (σ → ℂ) → ℂ) (z : σ → ℂ) : ℂ :=
  fderiv ℂ f z (Pi.single i 1) + (κ : ℂ)*
    ∑ j ∈ Finset.univ.erase i, analyticSwapDividedDifference i j f z

theorem continuous_dunklAnalytic (κ : ℝ) (i : σ) (f : (σ → ℂ) → ℂ)
    (hdf : Continuous (fun z => fderiv ℂ f z)) : Continuous (dunklAnalytic κ i f) := by
  unfold dunklAnalytic
  exact (hdf.clm_apply continuous_const).add
    (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      continuous_analyticSwapDividedDifference i j f hdf))

theorem dunklAnalytic_eq_offDiagonal (κ : ℝ) (i : σ) (f : (σ → ℂ) → ℂ)
    (hf : Differentiable ℂ f) (hdf : Continuous (fun z => fderiv ℂ f z))
    (z : σ → ℂ) (hregular : ∀ j, j ≠ i → z i ≠ z j) :
    dunklAnalytic κ i f z = dunklOffDiagonal κ i f z := by
  unfold dunklAnalytic dunklOffDiagonal
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  exact analyticSwapDividedDifference_of_ne i j f hf hdf z
    (hregular j (Finset.mem_erase.mp hj).1)

theorem dunklAnalytic_complexPolynomial (κ : ℝ) (i : σ)
    (p : MvPolynomial σ ℝ) (z : σ → ℂ) :
    dunklAnalytic κ i (fun w : σ → ℂ => aeval w p) z =
      aeval z (dunklPolynomial κ i p) := by
  rw [dunklAnalytic, fderiv_complexPolynomial_single]
  simp_rw [analyticSwapDividedDifference_complexPolynomial]
  have hs : (∑ j ∈ Finset.univ.erase i, aeval z (swapDividedDifference i j p)) =
      ∑ j : σ, aeval z (swapDividedDifference i j p) := by simp
  rw [hs, dunklPolynomial_apply, map_add, map_mul, map_sum, aeval_C]
  rfl

/-- The all-point joint eigen-equation, including every collision hyperplane. -/
theorem dunklAnalytic_dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ)
    (i : σ) (z : σ → ℂ) :
    dunklAnalytic κ i (dunklTaylorSum κ hκ a) z = (a i : ℂ)*dunklTaylorSum κ hκ a z := by
  have hK := differentiable_dunklTaylorSum κ hκ a
  have hdf := continuous_fderiv_dunklTaylorSum κ hκ a
  have heq : dunklAnalytic κ i (dunklTaylorSum κ hκ a) =
      fun w => (a i : ℂ)*dunklTaylorSum κ hκ a w := by
    apply Continuous.ext_on (dense_dunklRegularFor i)
      (continuous_dunklAnalytic κ i _ hdf) (continuous_const.mul hK.continuous)
    intro w hw
    rw [dunklAnalytic_eq_offDiagonal κ i _ hK hdf w hw]
    exact dunklOffDiagonal_dunklTaylorSum κ hκ a w i hw
  exact congrFun heq z

end OrbitalBeta.Foundations
