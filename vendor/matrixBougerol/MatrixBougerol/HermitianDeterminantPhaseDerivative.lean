module

public import MatrixBougerol.HermitianDeterminantPhaseLocal
public import MatrixBougerol.MatrixDetDifferential
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Actual real Fréchet differentiation of the unwrapped spectral arctangent
phase on the genuine Hermitian real space, through its proved LOCAL ratio-log
chart and the actual determinant derivative. -/

@[expose] public section

open Matrix Filter Set
open scoped BigOperators Topology Matrix.Norms.L2Operator
open CauchyMoments

namespace MatrixBougerol.HermitianDeterminantPhase

noncomputable def inclusion (N : ℕ) :
    HermitianMatrix N →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  { toFun := fun H => (H : Matrix (Fin N) (Fin N) ℂ)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := continuous_subtype_val }

noncomputable def plusIDifferential (N : ℕ) :
    HermitianMatrix N →L[ℝ] Matrix (Fin N) (Fin N) ℂ := Complex.I • inclusion N

noncomputable def determinantDifferential (N : ℕ) (H : HermitianMatrix N) :
    HermitianMatrix N →L[ℝ] ℂ :=
  ((MatrixDetDifferential.detDifferential
      (1 + Complex.I • (H : Matrix (Fin N) (Fin N) ℂ))).restrictScalars ℝ).comp (plusIDifferential N)

set_option backward.isDefEq.respectTransparency false in
lemma hasFDerivAt_one_add_I_smul (N : ℕ) (H : HermitianMatrix N) :
    HasFDerivAt
      (fun K : HermitianMatrix N => 1+Complex.I • (K : Matrix (Fin N) (Fin N) ℂ))
      (plusIDifferential N) H := by
  have hlin := (plusIDifferential N).hasFDerivAt (x := H)
  convert hlin.const_add (1 : Matrix (Fin N) (Fin N) ℂ) using 1
  funext K
  rfl

lemma hasFDerivAt_determinant (N : ℕ) (H : HermitianMatrix N) :
    HasFDerivAt (determinant N) (determinantDifferential N H) H := by
  exact ((MatrixDetDifferential.hasFDerivAt_det _).restrictScalars ℝ).comp H
    (hasFDerivAt_one_add_I_smul N H)

noncomputable def phaseDifferential (N : ℕ) (H : HermitianMatrix N) : HermitianMatrix N →L[ℝ] ℝ :=
  Complex.imCLM.comp ((determinant N H)⁻¹ • determinantDifferential N H)

set_option backward.isDefEq.respectTransparency false in
/-- Actual Fréchet derivative of the continuous unwrapped spectral phase;
no derivative of individual eigenvalues or global principal Logdet is used. -/
theorem hasFDerivAt_phase (N : ℕ) (H : HermitianMatrix N) :
    HasFDerivAt (phase N) (phaseDifferential N H) H := by
  let f := fun K : HermitianMatrix N => determinant N K / determinant N H
  let D := (determinant N H)⁻¹ • determinantDifferential N H
  have hD : HasFDerivAt f D H := by
    have hd := (hasFDerivAt_determinant N H).const_mul ((determinant N H)⁻¹)
    simpa only [f, D, div_eq_mul_inv, mul_comm] using hd
  have hvalue : f H = 1 := div_self (determinant_ne_zero N H)
  have hplane : f H ∈ Complex.slitPlane := by rw [hvalue]; exact Complex.one_mem_slitPlane
  have hlog := (Complex.hasStrictFDerivAt_log_real hplane).hasFDerivAt.comp H hD
  have hlog' : HasFDerivAt (fun K => Complex.log (f K)) D H := by
    rw [hvalue, inv_one, one_smul] at hlog
    convert hlog using 1 <;> ext K <;> rfl
  have him := Complex.imCLM.hasFDerivAt.comp H hlog'
  have hsum := him.const_add (phase N H)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [phase_sub_eq_imag_log_ratio_eventually N H] with K hK
  change phase N K = phase N H + (Complex.log (f K)).im
  dsimp only [f]
  linarith

/-- Actual phase differential, with factor order aligned with the proved
Jacobi formula; cyclicity may subsequently move the inverse to the left. -/
theorem phaseDifferential_apply (N : ℕ) (H K : HermitianMatrix N) :
    phaseDifferential N H K =
      (Matrix.trace ((K : Matrix (Fin N) (Fin N) ℂ) *
        (1+Complex.I • (H : Matrix (Fin N) (Fin N) ℂ))⁻¹)).re := by
  let A := (1 : Matrix (Fin N) (Fin N) ℂ) + Complex.I • (H : Matrix (Fin N) (Fin N) ℂ)
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (determinant_ne_zero N H))
  change ((determinant N H)⁻¹ * MatrixDetDifferential.detDifferential A
    (Complex.I • (K : Matrix (Fin N) (Fin N) ℂ))).im = _
  rw [MatrixDetDifferential.detDifferential_apply_of_isUnit A _ hA]
  change (A.det⁻¹ * (A.det * Matrix.trace ((Complex.I • (K : Matrix (Fin N) (Fin N) ℂ))*A⁻¹))).im = _
  have hdetA : A.det ≠ 0 := determinant_ne_zero N H
  rw [← mul_assoc, inv_mul_cancel₀ hdetA, one_mul,
    Matrix.smul_mul, Matrix.trace_smul]
  simp only [smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, A]

end MatrixBougerol.HermitianDeterminantPhase
