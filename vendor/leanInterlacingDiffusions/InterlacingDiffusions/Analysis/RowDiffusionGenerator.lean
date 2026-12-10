module

public import InterlacingDiffusions.Analysis.BrownianBlockHeat

/-! The coefficient-independent determinant step in §5.2, pp.53–54 of
arXiv:1607.07182v3. Scalar entry equations are explicit premises here: this
module does not derive them from (R), establish endpoint conditions, or identify
a transition law. Global row differentiability is an intermediate assumption. -/

@[expose] public section
noncomputable section
open Matrix Filter
open scoped Topology
open scoped BigOperators
namespace InterlacingDiffusions

/-- First source-coordinate derivative of the actual row determinant. -/
theorem deriv_rowKernelDet_update {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → ℝ → ℝ → I → ℝ) (t : ℝ) (w : I → ℝ) (i : I)
    (hfirst : ∀ j, DifferentiableAt ℝ (fun r => K i t r j) (w i)) :
    deriv (fun r => rowKernelDet K t (Function.update w i r)) (w i) =
      (Matrix.updateRow (fun a b => K a t (w a) b) i
        (fun j => deriv (fun r => K i t r j) (w i))).det := by
  let M : Matrix I I ℝ := fun a b => K a t (w a) b
  have hmatrix (r : ℝ) : (fun a b => K a t ((Function.update w i r) a) b : Matrix I I ℝ) =
      M.updateRow i (fun j => K i t r j) := by
    ext a b
    by_cases ha : a = i
    · subst a; simp [M, Matrix.updateRow]
    · simp [M, Matrix.updateRow, ha]
  have h := hasDerivAt_det_updateRow M i (fun r j => K i t r j)
    (fun j => deriv (fun r => K i t r j) (w i)) (w i)
    (fun j => (hfirst j).hasDerivAt)
  convert h.deriv using 1
  congr 1
  funext r
  exact congrArg Matrix.det (hmatrix r)

/-- Scalar row diffusion equations imply the full determinant equation.
This covers different diffusion/drift coefficients in every row, including
primal and dual rows. No positivity, boundary or transition-law claim is made. -/
theorem hasDerivAt_rowKernelDet_diffusion {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → ℝ → ℝ → I → ℝ) (a b : I → ℝ → ℝ) (t : ℝ) (w : I → ℝ)
    (hfirst : ∀ i r j, DifferentiableAt ℝ (fun u => K i t u j) r)
    (hsecond : ∀ i r j, DifferentiableAt ℝ (deriv (fun u => K i t u j)) r)
    (htime : ∀ i j, HasDerivAt (fun s => K i s (w i) j)
      (a i (w i) * deriv (deriv (fun u => K i t u j)) (w i) +
       b i (w i) * deriv (fun u => K i t u j) (w i)) t) :
    HasDerivAt (fun s => rowKernelDet K s w)
      (∑ i : I, (a i (w i) * deriv (deriv (fun r => rowKernelDet K t (Function.update w i r))) (w i) +
        b i (w i) * deriv (fun r => rowKernelDet K t (Function.update w i r)) (w i))) t
 := by
  have h := hasDerivAt_det_rows (fun s i j => K i s (w i) j)
    (fun i j => a i (w i) * deriv (deriv (fun u => K i t u j)) (w i) +
      b i (w i) * deriv (fun u => K i t u j) (w i)) t htime
  convert h using 1
  · rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [deriv_deriv_rowKernelDet_update K t w i (hfirst i) (hsecond i),
      deriv_rowKernelDet_update K t w i (hfirst i (w i))]
    symm
    calc
      _ = (Matrix.updateRow (fun c d => K c t (w c) d) i
          (a i (w i) • (fun j => deriv (deriv (fun u => K i t u j)) (w i)) +
           b i (w i) • (fun j => deriv (fun u => K i t u j) (w i)))).det := rfl
      _ = _ := by erw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        Matrix.det_updateRow_smul]

/-- Local row regularity suffices for the second coordinate derivative. -/
theorem deriv_deriv_rowKernelDet_update_of_eventually {I : Type*}
    [Fintype I] [DecidableEq I]
    (K : I → ℝ → ℝ → I → ℝ) (t : ℝ) (w : I → ℝ) (i : I)
    (hfirst : ∀ᶠ r in 𝓝 (w i), ∀ j, DifferentiableAt ℝ (fun u => K i t u j) r)
    (hsecond : ∀ j, DifferentiableAt ℝ (deriv (fun u => K i t u j)) (w i)) :
    deriv (deriv (fun r => rowKernelDet K t (Function.update w i r))) (w i) =
      (Matrix.updateRow (fun a b => K a t (w a) b) i
        (fun j => deriv (deriv (fun u => K i t u j)) (w i))).det := by
  let M : Matrix I I ℝ := fun a b => K a t (w a) b
  have he : deriv (fun r => rowKernelDet K t (Function.update w i r)) =ᶠ[𝓝 (w i)]
      (fun r => (M.updateRow i (fun j => deriv (fun u => K i t u j) r)).det) := by
    filter_upwards [hfirst] with r hr
    have hmatrix (u : ℝ) :
        (fun a b => K a t ((Function.update w i u) a) b : Matrix I I ℝ) =
          M.updateRow i (fun j => K i t u j) := by
      ext a b
      by_cases ha : a = i
      · subst a; simp [M, Matrix.updateRow]
      · simp [M, Matrix.updateRow, ha]
    have h := hasDerivAt_det_updateRow M i (fun u j => K i t u j)
      (fun j => deriv (fun u => K i t u j) r) r (fun j => (hr j).hasDerivAt)
    convert h.deriv using 1
    congr 1
    funext u
    exact congrArg Matrix.det (hmatrix u)
  rw [he.deriv_eq]
  exact (hasDerivAt_det_updateRow M i (fun r j => deriv (fun u => K i t u j) r)
    (fun j => deriv (deriv (fun u => K i t u j)) (w i)) (w i)
    (fun j => (hsecond j).hasDerivAt)).deriv

/-- Local scalar entry equations assemble into the determinant diffusion equation. -/
theorem hasDerivAt_rowKernelDet_diffusion_local {I : Type*} [Fintype I] [DecidableEq I]
    (K : I → ℝ → ℝ → I → ℝ) (a b : I → ℝ → ℝ) (t : ℝ) (w : I → ℝ)
    (hfirst : ∀ i, ∀ᶠ r in 𝓝 (w i), ∀ j, DifferentiableAt ℝ (fun u => K i t u j) r)
    (hsecond : ∀ i j, DifferentiableAt ℝ (deriv (fun u => K i t u j)) (w i))
    (htime : ∀ i j, HasDerivAt (fun s => K i s (w i) j)
      (a i (w i) * deriv (deriv (fun u => K i t u j)) (w i) +
       b i (w i) * deriv (fun u => K i t u j) (w i)) t) :
    HasDerivAt (fun s => rowKernelDet K s w)
      (∑ i : I, (a i (w i) * deriv (deriv (fun r => rowKernelDet K t (Function.update w i r))) (w i) +
        b i (w i) * deriv (fun r => rowKernelDet K t (Function.update w i r)) (w i))) t
 := by
  have h := hasDerivAt_det_rows (fun s i j => K i s (w i) j)
    (fun i j => a i (w i) * deriv (deriv (fun u => K i t u j)) (w i) +
      b i (w i) * deriv (fun u => K i t u j) (w i)) t htime
  convert h using 1
  · rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [deriv_deriv_rowKernelDet_update_of_eventually K t w i (hfirst i) (hsecond i),
      deriv_rowKernelDet_update K t w i ((hfirst i).self_of_nhds)]
    symm
    calc
      _ = (Matrix.updateRow (fun c d => K c t (w c) d) i
          (a i (w i) • (fun j => deriv (deriv (fun u => K i t u j)) (w i)) +
           b i (w i) • (fun j => deriv (fun u => K i t u j) (w i)))).det := rfl
      _ = _ := by erw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        Matrix.det_updateRow_smul]

end InterlacingDiffusions
