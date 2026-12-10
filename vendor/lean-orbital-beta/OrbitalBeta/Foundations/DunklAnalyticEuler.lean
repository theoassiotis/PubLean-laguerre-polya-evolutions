module

public import OrbitalBeta.Foundations.DunklTaylorGlobalEigenfunction
public import Mathlib.Algebra.BigOperators.Pi

/-! The exact global Euler identity for the actual derivative-plus-integral
Dunkl operators. Every collision point is included. No positivity, analytic
uniqueness theorem, Bessel identification or ODE argument is asserted. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
lemma swapComplexCoordinates_comm (i j : σ) (z : σ → ℂ) :
    swapComplexCoordinates j i z = swapComplexCoordinates i j z := by
  exact congrArg (fun e : Equiv.Perm σ => fun k => z (e k)) (Equiv.swap_comm j i)

omit [Fintype σ] in
lemma swapSegment_comm (i j : σ) (z : σ → ℂ) (t : ℝ) :
    swapSegment j i z t = swapSegment i j z t := by
  simp only [swapSegment, swapComplexCoordinates_comm i j z]

omit [Fintype σ] in
/-- Antisymmetry of the actual integral quotient holds without regularity assumptions. -/
theorem analyticSwapDividedDifference_antisymm (i j : σ) (f : (σ → ℂ) → ℂ)
    (z : σ → ℂ) :
    analyticSwapDividedDifference j i f z = -analyticSwapDividedDifference i j f z := by
  have hd : (Pi.single j 1-Pi.single i 1 : σ → ℂ) = -(Pi.single i 1-Pi.single j 1) := by
    abel
  unfold analyticSwapDividedDifference
  simp_rw [swapSegment_comm i j z, hd, map_neg]
  exact intervalIntegral.integral_neg

/-- Coordinate expansion of an actual continuous linear functional. -/
theorem sum_coordinate_mul_clm (L : (σ → ℂ) →L[ℂ] ℂ) (z : σ → ℂ) :
    (∑ i : σ, z i*L (Pi.single i 1)) = L z := by
  calc
    _ = ∑ i : σ, L (z i • (Pi.single i 1 : σ → ℂ)) := by
      simp only [map_smul, smul_eq_mul]
    _ = L (∑ i : σ, z i • (Pi.single i 1 : σ → ℂ)) := (map_sum L _ _).symm
    _ = L z := by rw [← pi_eq_sum_univ' z]

/-- The global doubled Euler identity for every complex C1 function. The
reflection terms are undivided, so all collision points are included. -/
theorem dunklAnalytic_euler (κ : ℝ) (f : (σ → ℂ) → ℂ)
    (hf : Differentiable ℂ f) (hdf : Continuous (fun z => fderiv ℂ f z))
    (z : σ → ℂ) :
    2*(∑ i : σ, z i*dunklAnalytic κ i f z) =
      2*(fderiv ℂ f z z)+(κ : ℂ)*
        (∑ i : σ,∑ j : σ, (f z-f (swapComplexCoordinates i j z))) := by
  have hs : (∑ i : σ,∑ j : σ,z j*analyticSwapDividedDifference i j f z) =
      -(∑ i : σ,∑ j : σ,z i*analyticSwapDividedDifference i j f z) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ j : σ,∑ i : σ, -(z j*analyticSwapDividedDifference j i f z) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [analyticSwapDividedDifference_antisymm j i f z]
        ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have ht : (∑ i : σ,∑ j : σ, (f z-f (swapComplexCoordinates i j z))) =
      2*(∑ i : σ,∑ j : σ,z i*analyticSwapDividedDifference i j f z) := by
    simp_rw [← mul_analyticSwapDividedDifference _ _ f hf hdf z, sub_mul,
      Finset.sum_sub_distrib]
    rw [hs]
    ring
  have he (i : σ) : (∑ j ∈ Finset.univ.erase i, analyticSwapDividedDifference i j f z) =
      ∑ j : σ, analyticSwapDividedDifference i j f z := by simp
  simp_rw [dunklAnalytic, he, mul_add, Finset.sum_add_distrib]
  rw [ht, sum_coordinate_mul_clm]
  simp_rw [mul_left_comm (z _) (κ : ℂ), ← Finset.mul_sum]
  ring

/-- The actual constructed kernel satisfies the weighted first-order Euler equation. -/
theorem sum_coordinate_mul_dunklAnalytic_dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (z : σ → ℂ) :
    (∑ i : σ, z i*dunklAnalytic κ i (dunklTaylorSum κ hκ a) z) =
      (∑ i : σ, (a i : ℂ)*z i)*dunklTaylorSum κ hκ a z := by
  simp_rw [dunklAnalytic_dunklTaylorSum, ← mul_assoc, mul_comm (z _) (_ : ℂ), ← Finset.sum_mul]

end OrbitalBeta.Foundations
