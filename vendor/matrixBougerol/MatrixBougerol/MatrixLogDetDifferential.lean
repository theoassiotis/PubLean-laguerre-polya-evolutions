module

public import MatrixBougerol.MatrixDetDifferential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Local logarithmic determinant differentiation with normalized branch.
The determinant ratio is1 at the base matrix, so no global principal-log
identity for the paper's factorwise complex powers is assumed. -/

@[expose] public section

open Matrix Filter
open scoped BigOperators Topology Matrix.Norms.Elementwise
open MatrixBougerol.MatrixDetDifferential

namespace MatrixBougerol.MatrixLogDetDifferential

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def localLogDet (A M : Matrix n n ℂ) : ℂ :=
  Complex.log (A.det⁻¹ * M.det)

noncomputable def logarithmicDifferential (A : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℂ] ℂ := A.det⁻¹ • detDifferential A

set_option backward.isDefEq.respectTransparency false in
theorem hasFDerivAt_localLogDet (A : Matrix n n ℂ) (hA : IsUnit A) :
    HasFDerivAt (localLogDet A) (logarithmicDifferential A) A := by
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hg : HasFDerivAt (fun M : Matrix n n ℂ => A.det⁻¹ * M.det)
      (logarithmicDifferential A) A :=
    HasFDerivAt.const_mul (𝕜 := ℂ) (hasFDerivAt_det A) A.det⁻¹
  have hunit : A.det⁻¹ * A.det = 1 := inv_mul_cancel₀ hdet
  have hlog := hg.clog (by rw [hunit]; exact Complex.one_mem_slitPlane)
  rw [hunit, inv_one, one_smul] at hlog
  convert hlog using 1 <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem logarithmicDifferential_apply (A H : Matrix n n ℂ) (hA : IsUnit A) :
    logarithmicDifferential A H = Matrix.trace (H*A⁻¹) := by
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  simp only [logarithmicDifferential, _root_.smul_apply, smul_eq_mul,
    detDifferential_apply_of_isUnit A H hA]
  rw [← mul_assoc, inv_mul_cancel₀ hdet, one_mul]

noncomputable def logNormDetDifferential (A : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((logarithmicDifferential A).restrictScalars ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- Actual real Fréchet derivative of log absolute determinant at every
invertible complex matrix, with no principal-branch restriction. -/
theorem hasFDerivAt_logNormDet (A : Matrix n n ℂ) (hA : IsUnit A) :
    HasFDerivAt (fun M : Matrix n n ℂ => Real.log ‖M.det‖)
      (logNormDetDifferential A) A := by
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hg : HasFDerivAt (localLogDet A)
      ((logarithmicDifferential A).restrictScalars ℝ) A :=
    HasFDerivAt.restrictScalars ℝ (hasFDerivAt_localLogDet A hA)
  have hr := Complex.reCLM.hasFDerivAt.comp A hg
  have hs := hr.add_const (Real.log ‖A.det‖)
  apply hs.congr_of_eventuallyEq
  filter_upwards [(hasFDerivAt_det A).continuousAt.eventually_ne hdet] with M hM
  simp only [Function.comp_apply, Complex.reCLM_apply, localLogDet, Complex.log_re,
    norm_mul, norm_inv]
  rw [Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr hdet)) (norm_ne_zero_iff.mpr hM),
    Real.log_inv]
  ring

theorem logNormDetDifferential_apply (A H : Matrix n n ℂ) (hA : IsUnit A) :
    logNormDetDifferential A H = (Matrix.trace (H*A⁻¹)).re := by
  change (logarithmicDifferential A H).re = _
  rw [logarithmicDifferential_apply A H hA]

end MatrixBougerol.MatrixLogDetDifferential
