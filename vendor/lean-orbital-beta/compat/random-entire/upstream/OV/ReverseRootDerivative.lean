module

public import OV.ReverseRootJacobian

/-! # Frechet derivative of Neretin's reverse interlacing map -/

@[expose] public section

open Finset Matrix Polynomial

namespace OV.Orbital

noncomputable def reverseRootDerivative {N : ℕ} (x : Tuple N) (y : Fin (N + 1) → ℝ) :
    (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
  (Matrix.toLin' (reverseRootJacobianMatrix x.x y)).toContinuousLinearMap

theorem hasFDerivAt_reverseRootMap {N : ℕ} (x : Tuple N) (y : Fin (N + 1) → ℝ) :
    HasFDerivAt (reverseRootMap x) (reverseRootDerivative x y) y := by
  classical
  let dp (i : Fin N) : (Fin (N + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin (N + 1), (∏ k ∈ univ.erase j, (x.x i - y k)) •
      (-ContinuousLinearMap.proj (R := ℝ) j)
  have hp (i : Fin N) : HasFDerivAt
      (fun u : Fin (N + 1) → ℝ => ∏ j, (x.x i - u j)) (dp i) y :=
    HasFDerivAt.finsetProd (fun j _ => (hasFDerivAt_apply j y).const_sub (x.x i))
  let ds : (Fin (N + 1) → ℝ) →L[ℝ] ℝ := ∑ j, ContinuousLinearMap.proj (R := ℝ) j
  have hj (j : Fin (N + 1)) : HasFDerivAt
      (fun u : Fin (N + 1) → ℝ => u j) (ContinuousLinearMap.proj (R := ℝ) j) y := hasFDerivAt_apply j y
  have hs : HasFDerivAt (fun u : Fin (N + 1) → ℝ => (∑ j, u j) - ∑ i, x.x i) ds y := by
    simpa only [Finset.sum_apply] using
      (HasFDerivAt.sum (u := univ) (fun j _ => hj j)).sub_const (∑ i, x.x i)
  let dg : Fin (N + 1) → (Fin (N + 1) → ℝ) →L[ℝ] ℝ :=
    Fin.lastCases ds (fun i => (∏ k ∈ univ.erase i, (x.x i - x.x k))⁻¹ • (-dp i))
  have hg : HasFDerivAt (reverseRootMap x) (ContinuousLinearMap.pi dg) y := by
    apply hasFDerivAt_pi.mpr
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [reverseRootMap, Fin.snoc_last, dg, Fin.lastCases_last] using hs
    | cast i =>
      have he := (hp i).neg.const_mul (∏ k ∈ univ.erase i, (x.x i - x.x k))⁻¹
      convert he using 1
      · funext u; simp [reverseRootMap, div_eq_mul_inv, mul_comm]
      · simp [dg]
  apply hg.congr_fderiv
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.toMatrix'.injective
  ext i j
  rw [LinearMap.toMatrix'_apply]
  induction i using Fin.lastCases <;>
    simp [reverseRootDerivative, Matrix.toLin'_apply, reverseRootJacobianMatrix,
      coordinateDeletePolynomial, Polynomial.eval_prod, dg, ds, dp,
      Matrix.mulVec, dotProduct, Pi.single_apply]

theorem abs_det_reverseRootDerivative {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    |(reverseRootDerivative x y).det| = |(Matrix.vandermonde y).det| / |(Matrix.vandermonde x.x).det| := by
  unfold reverseRootDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin']
  exact abs_det_reverseRootJacobianMatrix x.x hx.injective y
    (Fin.strictAnti_iff_succ_lt.mpr (fun i => (hy i).2.trans (hy i).1)).injective

end OV.Orbital
