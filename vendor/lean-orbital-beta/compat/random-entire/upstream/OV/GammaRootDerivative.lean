module

public import OV.GammaRootJacobian
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Differentiability of the augmented residue substitution -/

@[expose] public section

open Finset Matrix

namespace OV.Orbital

/-- The Gamma vector corresponding to roots r_0,...,r_(N-1) and total r_N.
It is a polynomial map, with a constant denominator for each top-row point. -/
noncomputable def gammaRootMap {N : ℕ} (y : Fin (N + 1) → ℝ)
    (r : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℝ :=
  (topDeleteProduct y j)⁻¹ * (r (Fin.last N) * ∏ i : Fin N, (y j - r i.castSucc))

noncomputable def gammaRootDerivative {N : ℕ} (y : Fin (N + 1) → ℝ)
    (r : Fin (N + 1) → ℝ) : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
  (Matrix.toLin' (gammaRootJacobianMatrix y (fun i => r i.castSucc) (r (Fin.last N)))).toContinuousLinearMap

theorem hasFDerivAt_gammaRootMap {N : ℕ} (y : Fin (N + 1) → ℝ) (r : Fin (N + 1) → ℝ) :
    HasFDerivAt (gammaRootMap y) (gammaRootDerivative y r) r := by
  classical
  let dp (j : Fin (N + 1)) : (Fin (N + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin N, (∏ k ∈ univ.erase i, (y j - r k.castSucc)) •
      (-ContinuousLinearMap.proj (R := ℝ) i.castSucc)
  have hp (j : Fin (N + 1)) :
      HasFDerivAt (fun u : Fin (N + 1) → ℝ => ∏ i : Fin N, (y j - u i.castSucc)) (dp j) r :=
    HasFDerivAt.finsetProd (fun i _ => (hasFDerivAt_apply i.castSucc r).const_sub (y j))
  let dg (j : Fin (N + 1)) := (topDeleteProduct y j)⁻¹ •
    (r (Fin.last N) • dp j + (∏ k : Fin N, (y j - r k.castSucc)) •
      ContinuousLinearMap.proj (R := ℝ) (Fin.last N))
  have hg : HasFDerivAt (gammaRootMap y) (ContinuousLinearMap.pi dg) r :=
    hasFDerivAt_pi.mpr (fun j => ((hasFDerivAt_apply (Fin.last N) r).mul (hp j)).const_mul _)
  apply hg.congr_fderiv
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.toMatrix'.injective
  ext j i
  rw [LinearMap.toMatrix'_apply]
  induction i using Fin.lastCases with
  | last =>
    simp [gammaRootDerivative, Matrix.toLin'_apply, gammaRootJacobianMatrix,
      augmentedEvaluationMatrix, augmentedRootPolynomials, Polynomial.eval_prod,
      dg, dp,
      Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  | cast i =>
    simp [gammaRootDerivative, Matrix.toLin'_apply, gammaRootJacobianMatrix,
      augmentedEvaluationMatrix, augmentedRootPolynomials, coordinateDeletePolynomial,
      Polynomial.eval_prod, dg, dp,
      Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm, mul_left_comm, Finset.mul_sum]

end OV.Orbital
