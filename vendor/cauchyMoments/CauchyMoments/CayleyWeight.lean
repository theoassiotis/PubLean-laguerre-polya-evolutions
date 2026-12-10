module
public import CauchyMoments.CayleyMatrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The corrected positive circular weight

The source Cayley convention gives (I+U)(I+U*)=4(I+H²)⁻¹ and the exact
determinant factor 4^N. The modulus weight equals the real power of its
positive Gram determinant. Replacing I+U by I+U² would not satisfy these
identities. These are operator identities and do not assert a Haar law.
-/

public section
noncomputable section
open Matrix
namespace CauchyMoments

theorem one_add_hermitian_sq_eq_cfc {N : ℕ} (H : HermitianMatrix N) :
    1+(H:Matrix (Fin N) (Fin N) ℂ)^2=
      hermitianComplexCFC (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian
        (fun x => ((1+x^2:ℝ):ℂ)) := by
  have he : (1:Matrix (Fin N) (Fin N) ℂ)=hermitianComplexCFC _ H.isHermitian (fun _ => 1) := by
    rw [hermitianComplexCFC_const,one_smul]
  conv_lhs => rw [pow_two,←hermitianComplexCFC_id (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian,
    hermitianComplexCFC_mul,he,hermitianComplexCFC_add]
  congr 1
  funext x
  push_cast
  ring

/-- The actual positive operator associated with the circular weight. -/
theorem cayley_positive_operator_identity {N : ℕ} (H : HermitianMatrix N) :
    (1+(hermitianCayley H:Matrix (Fin N) (Fin N) ℂ))*
      (1+star (hermitianCayley H:Matrix (Fin N) (Fin N) ℂ))=
        (4:ℂ) • (1+(H:Matrix (Fin N) (Fin N) ℂ)^2)⁻¹ := by
  have hs : 1+star (hermitianCayley H:Matrix (Fin N) (Fin N) ℂ)=
      star (1+(hermitianCayley H:Matrix (Fin N) (Fin N) ℂ)) := by simp
  rw [hs,one_add_hermitianCayley_eq_cfc,hermitianComplexCFC_star,
    hermitianComplexCFC_mul,one_add_hermitian_sq_eq_cfc,
    hermitianComplexCFC_inv _ H.isHermitian _ (fun x => by exact_mod_cast (by positivity : (1+x^2:ℝ)≠0)),
    hermitianComplexCFC_smul]
  congr 1
  funext x
  change (1+scalarCayley x)*(starRingEnd ℂ) (1+scalarCayley x)=_
  rw [Complex.mul_conj,normSq_one_add_scalarCayley]
  push_cast
  rfl

/-- Determinant modulus squared, with the source Cayley convention and its
exact dimension-dependent factor. -/
theorem cayley_det_norm_sq {N : ℕ} (H : HermitianMatrix N) :
    ‖Matrix.det (1+(hermitianCayley H:Matrix (Fin N) (Fin N) ℂ))‖^2=
      4^N/(Matrix.det (1+(H:Matrix (Fin N) (Fin N) ℂ)^2)).re := by
  have hp := congrArg Matrix.det (cayley_positive_operator_identity H)
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_nonsing_inv] at hp
  have hs : Matrix.det (1+star (hermitianCayley H:Matrix (Fin N) (Fin N) ℂ))=
      star (Matrix.det (1+(hermitianCayley H:Matrix (Fin N) (Fin N) ℂ))) := by
    have he : 1+star (hermitianCayley H:Matrix (Fin N) (Fin N) ℂ)=
        star (1+(hermitianCayley H:Matrix (Fin N) (Fin N) ℂ)) := by simp
    rw [he]
    exact Matrix.det_conjTranspose _
  rw [hs] at hp
  change _*(starRingEnd ℂ) _=_ at hp
  rw [Complex.mul_conj'] at hp
  rw [det_one_add_sq_of_isHermitian _ H.isHermitian] at hp ⊢
  rw [Ring.inverse_eq_inv] at hp
  have hr := congrArg Complex.re hp
  simpa only [←Complex.ofReal_pow,←Complex.ofReal_inv,←Complex.ofReal_mul,Complex.ofReal_re,
    Fintype.card_fin,←Complex.ofReal_ofNat,div_eq_mul_inv] using hr

/-- The modulus weight is the real power of a positive Gram determinant.
This identity holds for all matrices, including singular I+U. -/
theorem norm_det_one_add_rpow {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) :
    ‖Matrix.det (1+U)‖^(2*s)=(Matrix.det ((1+U)*(1+star U))).re^s := by
  have he : Matrix.det (1+star U)=star (Matrix.det (1+U)) := by
    have hs : 1+star U=star (1+U) := by simp
    rw [hs]
    exact Matrix.det_conjTranspose _
  rw [Matrix.det_mul,he]
  change _ = ((Matrix.det (1+U))*(starRingEnd ℂ) (Matrix.det (1+U))).re^s
  rw [Complex.mul_conj',←Complex.ofReal_pow,Complex.ofReal_re]
  rw [←Real.rpow_two,Real.rpow_mul (norm_nonneg _)]

/-- Exact pullback of the corrected circular numerator for every real s. -/
theorem cayley_modulus_weight {N : ℕ} (H : HermitianMatrix N) (s : ℝ) :
    ‖Matrix.det (1+(hermitianCayley H:Matrix (Fin N) (Fin N) ℂ))‖^(2*s)=
      (4:ℝ)^((N:ℝ)*s)*(Matrix.det (1+(H:Matrix (Fin N) (Fin N) ℂ)^2)).re^(-s) := by
  have hpow := Real.rpow_natCast_mul (norm_nonneg (Matrix.det (1+(hermitianCayley H:Matrix (Fin N) (Fin N) ℂ)))) 2 s
  norm_num only [Nat.cast_ofNat] at hpow
  rw [hpow,cayley_det_norm_sq,
    Real.div_rpow (by positivity) (det_one_add_sq_re_pos _ H.isHermitian).le,
    ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4) N s,
    Real.rpow_neg (det_one_add_sq_re_pos _ H.isHermitian).le,div_eq_mul_inv]

end CauchyMoments
end
