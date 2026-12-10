/- Pointwise spectral formulas for Hermitian determinant weights and trace observables. -/
module
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.Trace
public import CauchyMoments.CauchyPolynomialIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Ring

/-!
# Spectral formulas for actual Hermitian matrices

Mathlib's Hermitian spectral theorem and continuous functional calculus give
the determinant of `1 + H^2` as the positive product `∏ (1 + λ_i^2)`.
The real determinant weight therefore equals the product of the scalar
Cauchy weights. The determinant of the actual functional-calculus matrix
power `(1 + H^2)^(-s-N)` is identified with this scalar determinant weight.

A complex-valued function on the real spectrum is applied using the actual
real continuous functional calculus on its real and imaginary parts. Its
unitary diagonalization and trace formula are proved, including the source
absolute-power observable. The observable is defined as a matrix functional
calculus expression, rather than by declaring its trace to be an eigenvalue
sum. These are pointwise matrix identities; no Weyl integration or spectral
pushforward of a matrix probability law is assumed here.
-/

public section
noncomputable section
open Matrix
namespace CauchyMoments

private theorem det_unitary_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.det (Unitary.conjStarAlgAut ℂ _ U D)=Matrix.det D := by
  rw [Unitary.conjStarAlgAut_apply,Matrix.det_mul,Matrix.det_mul]
  calc
    _ = Matrix.det D*(Matrix.det (U:Matrix (Fin N) (Fin N) ℂ)*
        Matrix.det (star (U:Matrix (Fin N) (Fin N) ℂ))) := by ring
    _ = Matrix.det D := by
      rw [←Matrix.det_mul,←Unitary.coe_star,Unitary.coe_mul_star_self,Matrix.det_one,mul_one]

private theorem trace_unitary_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (Unitary.conjStarAlgAut ℂ _ U D)=Matrix.trace D := by
  rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self,Matrix.one_mul]

theorem det_real_cfc_of_isHermitian {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) (f : ℝ → ℝ) :
    Matrix.det (cfc f H)=Complex.ofReal (∏ i : Fin N, f (hH.eigenvalues i)) := by
  rw [hH.cfc_eq,Matrix.IsHermitian.cfc,det_unitary_conjugate,Matrix.det_diagonal]
  simp only [Function.comp_apply,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_prod]

theorem det_one_add_sq_of_isHermitian {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) :
    Matrix.det (1+H^2)=Complex.ofReal (∏ i : Fin N, (1+(hH.eigenvalues i)^2)) := by
  have he : cfc (fun x : ℝ => 1+x^2) H=1+H^2 := by
    rw [cfc_const_add 1 (fun x : ℝ => x^2) H (by fun_prop) hH.isSelfAdjoint,
      cfc_pow_id H 2 hH.isSelfAdjoint]
    simp
  rw [←he]
  exact det_real_cfc_of_isHermitian H hH _

theorem det_one_add_sq_re_pos {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) : 0<(Matrix.det (1+H^2)).re := by
  rw [det_one_add_sq_of_isHermitian H hH,Complex.ofReal_re]
  apply Finset.prod_pos
  intro i _
  positivity

theorem det_one_add_sq_im_eq_zero {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) : (Matrix.det (1+H^2)).im=0 := by
  rw [det_one_add_sq_of_isHermitian H hH,Complex.ofReal_im]

@[expose] def hermitianDeterminantWeight {N : ℕ} (s : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (_hH : H.IsHermitian) : ℝ := (Matrix.det (1+H^2)).re^(-(s+(N:ℝ)))

theorem hermitianDeterminantWeight_eq_prod {N : ℕ} (s : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) :
    hermitianDeterminantWeight s H hH=∏ i : Fin N, cauchyWeight (s+(N:ℝ)) (hH.eigenvalues i) := by
  unfold hermitianDeterminantWeight
  rw [det_one_add_sq_of_isHermitian H hH,Complex.ofReal_re]
  exact (Real.finsetProd_rpow _ _ (fun i _ => by positivity) _).symm

theorem hermitianDeterminantWeight_pos {N : ℕ} (s : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) : 0<hermitianDeterminantWeight s H hH :=
  Real.rpow_pos_of_pos (det_one_add_sq_re_pos H hH) _

theorem hermitianCauchyPower_eq_cfc {N : ℕ} (s : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) :
    cfc (fun x : ℝ => x^(-s-(N:ℝ))) (1+H^2)=
      cfc (fun x : ℝ => (1+x^2)^(-s-(N:ℝ))) H := by
  have hfinite : (spectrum ℝ H).Finite := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have he : cfc (fun x : ℝ => 1+x^2) H=1+H^2 := by
    rw [cfc_const_add 1 (fun x : ℝ => x^2) H (by fun_prop) hH.isSelfAdjoint,
      cfc_pow_id H 2 hH.isSelfAdjoint]
    simp
  have hc := cfc_comp' (fun x : ℝ => x^(-s-(N:ℝ))) (fun x : ℝ => 1+x^2) H
    ((hfinite.image _).continuousOn _) (hfinite.continuousOn _) hH.isSelfAdjoint
  rw [he] at hc
  exact hc.symm

theorem det_cauchy_matrixPower_of_isHermitian {N : ℕ} (s : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) :
    Matrix.det (cfc (fun x : ℝ => x^(-s-(N:ℝ))) (1+H^2))=
      Complex.ofReal (hermitianDeterminantWeight s H hH) := by
  rw [hermitianCauchyPower_eq_cfc s H hH,det_real_cfc_of_isHermitian H hH]
  congr 1
  unfold hermitianDeterminantWeight
  rw [det_one_add_sq_of_isHermitian H hH,Complex.ofReal_re,
    show -s-(N:ℝ)=-(s+(N:ℝ)) by ring]
  exact Real.finsetProd_rpow _ _ (fun i _ => by positivity) _

theorem trace_real_cfc_of_isHermitian {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) (f : ℝ → ℝ) :
    Matrix.trace (cfc f H)=∑ i : Fin N, Complex.ofReal (f (hH.eigenvalues i)) := by
  rw [hH.cfc_eq,Matrix.IsHermitian.cfc,trace_unitary_conjugate,Matrix.trace_diagonal]
  simp only [Function.comp_apply,RCLike.ofReal_eq_complex_ofReal]

@[expose] def hermitianComplexCFC {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (_hH : H.IsHermitian) (f : ℝ → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  cfc (fun x => (f x).re) H+Complex.I • cfc (fun x => (f x).im) H

theorem trace_hermitianComplexCFC {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) (f : ℝ → ℂ) :
    Matrix.trace (hermitianComplexCFC H hH f)=∑ i : Fin N, f (hH.eigenvalues i) := by
  rw [hermitianComplexCFC,Matrix.trace_add,Matrix.trace_smul,
    trace_real_cfc_of_isHermitian H hH,trace_real_cfc_of_isHermitian H hH]
  simp only [smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [mul_comm] using Complex.re_add_im (f (hH.eigenvalues i))

theorem hermitianComplexCFC_spectral {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) (f : ℝ → ℂ) :
    hermitianComplexCFC H hH f=Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
      (Matrix.diagonal (fun i => f (hH.eigenvalues i))) := by
  rw [hermitianComplexCFC,hH.cfc_eq,hH.cfc_eq,Matrix.IsHermitian.cfc,Matrix.IsHermitian.cfc]
  rw [←map_smul,←map_add,←Matrix.diagonal_smul,Matrix.diagonal_add]
  congr 1
  apply congrArg Matrix.diagonal
  funext i
  simp only [Function.comp_apply,Pi.smul_apply,
    RCLike.ofReal_eq_complex_ofReal,smul_eq_mul]
  simpa only [mul_comm] using Complex.re_add_im (f (hH.eigenvalues i))

theorem hermitianComplexCFC_ofReal {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) (f : ℝ → ℝ) :
    hermitianComplexCFC H hH (fun x => (f x:ℂ))=cfc f H := by
  simp only [hermitianComplexCFC,Complex.ofReal_re,Complex.ofReal_im,
    cfc_const_zero,smul_zero,add_zero]

@[expose] def hermitianMomentObservable {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) (k : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  hermitianComplexCFC H hH (fun x : ℝ =>
    ((|x|:ℝ):ℂ)^(2*k+2)+((|x|:ℝ):ℂ)^(2*k))

theorem trace_hermitianMomentObservable {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) (k : ℂ) :
    Matrix.trace (hermitianMomentObservable H hH k)=
      ∑ i : Fin N, (((|hH.eigenvalues i|:ℝ):ℂ)^(2*k+2)+
        ((|hH.eigenvalues i|:ℝ):ℂ)^(2*k)) := by
  exact trace_hermitianComplexCFC H hH _


private theorem absolutePower_sum_eq (k : ℂ) (hk : -1/2<k.re) (x : ℝ) :
    ((|x|:ℝ):ℂ)^(2*k)+((|x|:ℝ):ℂ)^(2*k+2)=
      ((|x|:ℝ):ℂ)^(2*k)*((1+x^2:ℝ):ℂ) := by
  by_cases hx : x=0
  · subst x
    have he : 2*k+2≠0 := by
      intro h
      have hh := congrArg Complex.re h
      norm_num [Complex.add_re,Complex.mul_re] at hh
      linarith
    simp [Complex.zero_cpow he]
  · have hbase : ((|x|:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hx)
    rw [Complex.cpow_add _ _ hbase,Complex.cpow_two]
    have habs : (((|x|:ℝ):ℂ)^2)=((x^2:ℝ):ℂ) := by
      rw [←Complex.ofReal_pow,sq_abs]
    rw [habs,Complex.ofReal_add,Complex.ofReal_one]
    ring

theorem trace_hermitianMomentObservable_eq_weighted_sum {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) (k : ℂ) (hk : -1/2<k.re) :
    Matrix.trace (hermitianMomentObservable H hH k)=
      ∑ i : Fin N, ((|hH.eigenvalues i|:ℝ):ℂ)^(2*k)*((1+(hH.eigenvalues i)^2:ℝ):ℂ) := by
  rw [trace_hermitianMomentObservable]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm]
  exact absolutePower_sum_eq k hk (hH.eigenvalues i)

end CauchyMoments
end
