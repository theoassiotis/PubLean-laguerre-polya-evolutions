module
public import CauchyMoments.HermitianClassObservables
import Mathlib.Tactic.Ring
/-!
# Algebra of the actual complex Hermitian functional calculus

The finite spectral theorem proves multiplication, addition, constants,
star, pointwise inverse and unitary-valued calculus for arbitrary complex
functions on a Hermitian spectrum. These are actual matrix equalities and
support the rational matrix Cayley transform.
-/

public section
noncomputable section
open Matrix
namespace CauchyMoments

theorem hermitianComplexCFC_mul {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (f g : ℝ → ℂ) :
    hermitianComplexCFC H hH f*hermitianComplexCFC H hH g=
      hermitianComplexCFC H hH (fun x => f x*g x) := by
  rw [hermitianComplexCFC_spectral,hermitianComplexCFC_spectral,hermitianComplexCFC_spectral,
    ←map_mul,Matrix.diagonal_mul_diagonal]

theorem hermitianComplexCFC_add {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (f g : ℝ → ℂ) :
    hermitianComplexCFC H hH f+hermitianComplexCFC H hH g=
      hermitianComplexCFC H hH (fun x => f x+g x) := by
  rw [hermitianComplexCFC_spectral,hermitianComplexCFC_spectral,hermitianComplexCFC_spectral,
    ←map_add,Matrix.diagonal_add]

theorem hermitianComplexCFC_sub {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (f g : ℝ → ℂ) :
    hermitianComplexCFC H hH f-hermitianComplexCFC H hH g=
      hermitianComplexCFC H hH (fun x => f x-g x) := by
  rw [hermitianComplexCFC_spectral,hermitianComplexCFC_spectral,hermitianComplexCFC_spectral,
    ←map_sub,Matrix.diagonal_sub]

theorem hermitianComplexCFC_const {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (c : ℂ) : hermitianComplexCFC H hH (fun _ => c)=c • (1:Matrix (Fin N) (Fin N) ℂ) := by
  rw [hermitianComplexCFC_spectral]
  have he : Matrix.diagonal (fun _ : Fin N => c)=c • (1:Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.smul_apply,h]
  rw [he,map_smul,map_one]

theorem hermitianComplexCFC_smul {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (c : ℂ) (f : ℝ → ℂ) :
    c • hermitianComplexCFC H hH f=hermitianComplexCFC H hH (fun x => c*f x) := by
  simpa only [hermitianComplexCFC_const,smul_mul_assoc,one_mul] using
    hermitianComplexCFC_mul H hH (fun _ => c) f

theorem hermitianComplexCFC_id {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) :
    hermitianComplexCFC H hH (fun x => (x:ℂ))=H := by
  rw [hermitianComplexCFC_ofReal]
  exact cfc_id' ℝ H

theorem hermitianComplexCFC_star {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (f : ℝ → ℂ) :
    star (hermitianComplexCFC H hH f)=hermitianComplexCFC H hH (fun x => star (f x)) := by
  rw [hermitianComplexCFC_spectral,hermitianComplexCFC_spectral,←map_star]
  simp only [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Pi.star_def]

theorem hermitianComplexCFC_inv {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (f : ℝ → ℂ) (hf : ∀ x,f x≠0) :
    (hermitianComplexCFC H hH f)⁻¹=hermitianComplexCFC H hH (fun x => (f x)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [hermitianComplexCFC_mul]
  have he : (fun x : ℝ => (f x)⁻¹*f x)=(fun _ => 1) :=
    funext (fun x => inv_mul_cancel₀ (hf x))
  rw [he,hermitianComplexCFC_const,one_smul]

theorem hermitianComplexCFC_unitary {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (f : ℝ → ℂ) (hf : ∀ x,star (f x)*f x=1) :
    hermitianComplexCFC H hH f ∈ unitary (Matrix (Fin N) (Fin N) ℂ) := by
  rw [Unitary.mem_iff]
  constructor
  · rw [hermitianComplexCFC_star,hermitianComplexCFC_mul]
    rw [show (fun x => star (f x)*f x)=(fun _ => 1) from funext hf,
      hermitianComplexCFC_const,one_smul]
  · rw [hermitianComplexCFC_star,hermitianComplexCFC_mul]
    have he : (fun x => f x*star (f x))=(fun _ => 1) := by
      funext x
      rw [mul_comm,hf x]
    rw [he,hermitianComplexCFC_const,one_smul]

theorem det_hermitianComplexCFC {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (f : ℝ → ℂ) : Matrix.det (hermitianComplexCFC H hH f)=∏ i : Fin N,f (hH.eigenvalues i) := by
  rw [hermitianComplexCFC_spectral,det_unitary_conjugation,Matrix.det_diagonal]

theorem isUnit_hermitianComplexCFC {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (f : ℝ → ℂ) (hf : ∀ x,f x≠0) : IsUnit (hermitianComplexCFC H hH f) := by
  rw [Matrix.isUnit_iff_isUnit_det,det_hermitianComplexCFC,isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hf (hH.eigenvalues i))

end CauchyMoments
end
