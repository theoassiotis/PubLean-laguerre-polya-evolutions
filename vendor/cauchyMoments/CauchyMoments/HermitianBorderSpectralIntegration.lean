module
public import CauchyMoments.HermitianBorderRadial
public import CauchyMoments.HermitianBorderSpectrum
public import CauchyMoments.SecularIntegration
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-!
# Actual fixed-diagonal Hermitian border spectral integration

The real radial border at the literal secular coordinates has the prescribed
characteristic polynomial. The actual Hermitian spectral theorem therefore
identifies its class-function value with the value on the real diagonal.

Combining the proved radial phase integral and the proved secular Jacobian
change of variables gives the actual fixed-diagonal spectral integral. The
weighted version removes the positive Vandermonde ratio and matches the
kernel used in ordered Weyl induction. No spectral integration formula or
conditional transport premise is assumed.
-/

public section
noncomputable section
open Polynomial Matrix MeasureTheory Set
open scoped ENNReal
namespace CauchyMoments

/-- The radial border obtained from actual secular coordinates has the
prospective roots as its actual spectrum. Hence every class function agrees
with its value on that real diagonal matrix. -/
theorem HermitianClassFunction.radialBorder_secularForward_eq_diagonal
    {n : ℕ} {E : Type*} {F : HermitianMatrix (n+1) → E}
    (hclass : HermitianClassFunction F) (x : Fin n → ℝ) (hx : StrictMono x)
    (lam : Fin (n+1) → ℝ) (hinter : strictSecularInterlacing x lam) :
    F (hermitianRadialBorder x (secularForward x hx.injective lam).1
      (secularForward x hx.injective lam).2) = F (hermitianDiagonal lam) := by
  let ar := secularForward x hx.injective lam
  have hnorm (i : Fin n) : Complex.normSq (Real.sqrt (ar.2 i):ℂ)=ar.2 i := by
    rw [Complex.normSq_ofReal]
    exact Real.mul_self_sqrt (secularForward_residue_pos x hx lam hinter i).le
  have hpoly : hermitianArrowPolynomial x ar.1 (fun i => (Real.sqrt (ar.2 i):ℂ)) =
      ∏ j : Fin (n+1), (X-C (lam j)) := by
    change secularPolynomial x ar.1 (fun i => Complex.normSq (Real.sqrt (ar.2 i):ℂ)) = _
    simp_rw [hnorm]
    exact secularPolynomial_forward_eq_nodes_product x hx.injective lam
  obtain ⟨U,hU⟩ := unitary_similarity_hermitianBorder_diagonal x ar.1
    (fun i => (Real.sqrt (ar.2 i):ℂ)) lam hpoly
  have he : hermitianRadialBorder x ar.1 ar.2 = hermitianConjugate U (hermitianDiagonal lam) := by
    apply Subtype.ext
    exact hU
  change F (hermitianRadialBorder x ar.1 ar.2) = _
  rw [he]
  exact hclass U (hermitianDiagonal lam)

/-- The actual fixed-diagonal Hermitian border integral in strict secular
coordinates, with the computed radial and secular Jacobians. -/
theorem hermitianBorderIntegral_diagonal_eq_spectral {n : ℕ}
    (F : HermitianMatrix (n+1) → ℝ≥0∞) (hF : Measurable F)
    (hclass : HermitianClassFunction F) (x : Fin n → ℝ) (hx : StrictMono x) :
    hermitianBorderIntegral F (hermitianDiagonal x) =
      (ENNReal.ofReal Real.pi)^n *
        ∫⁻ lam in {lam : Fin (n+1) → ℝ | strictSecularInterlacing x lam},
          ENNReal.ofReal |eigenvalueVandermonde lam/eigenvalueVandermonde x| *
            F (hermitianDiagonal lam) := by
  rw [hermitianBorderIntegral_diagonal_eq_radial F hF hclass x,
    lintegral_secular_change_of_variables x hx
      (fun ar => F (hermitianRadialBorder x ar.1 ar.2))
      (hF.comp (measurable_hermitianRadialBorder x))]
  congr 1
  apply setLIntegral_congr_fun (measurableSet_strictSecularInterlacing x)
  intro lam hlam
  dsimp only
  rw [hclass.radialBorder_secularForward_eq_diagonal x hx lam hlam]

private theorem strictSecularInterlacing_set_eq {n : ℕ} (x : Fin n → ℝ) :
    {lam : Fin (n+1) → ℝ | strictSecularInterlacing x lam} =
      {lam : Fin (n+1) → ℝ | x ∈ interlacingBox lam} := by
  ext lam
  simp only [mem_ofPred_eq,mem_interlacingBox,strictSecularInterlacing]

/-- The weighted fixed-diagonal border identity in the form used by the
ordered Weyl recursion. Positivity on the interlacing chamber removes the
absolute Vandermonde ratio. -/
theorem weighted_hermitianBorderIntegral_diagonal_eq_spectral {n : ℕ}
    (F : HermitianMatrix (n+1) → ℝ≥0∞) (hF : Measurable F)
    (hclass : HermitianClassFunction F) (x : Fin n → ℝ) (hx : StrictMono x) :
    ENNReal.ofReal ((eigenvalueVandermonde x)^2)*hermitianBorderIntegral F (hermitianDiagonal x) =
      (ENNReal.ofReal Real.pi)^n *
        ∫⁻ lam in {lam : Fin (n+1) → ℝ | x ∈ interlacingBox lam},
          ENNReal.ofReal (eigenvalueVandermonde x)*
            (ENNReal.ofReal (eigenvalueVandermonde lam)*F (hermitianDiagonal lam)) := by
  rw [hermitianBorderIntegral_diagonal_eq_spectral F hF hclass x hx]
  calc
    _ = (ENNReal.ofReal Real.pi)^n *
        (ENNReal.ofReal ((eigenvalueVandermonde x)^2)*
          ∫⁻ lam in {lam : Fin (n+1) → ℝ | strictSecularInterlacing x lam},
            ENNReal.ofReal |eigenvalueVandermonde lam/eigenvalueVandermonde x| *
              F (hermitianDiagonal lam)) := by ring
    _ = (ENNReal.ofReal Real.pi)^n *
        ∫⁻ lam in {lam : Fin (n+1) → ℝ | strictSecularInterlacing x lam},
          ENNReal.ofReal ((eigenvalueVandermonde x)^2)*
            (ENNReal.ofReal |eigenvalueVandermonde lam/eigenvalueVandermonde x| *
              F (hermitianDiagonal lam)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = (ENNReal.ofReal Real.pi)^n *
        ∫⁻ lam in {lam : Fin (n+1) → ℝ | strictSecularInterlacing x lam},
          ENNReal.ofReal (eigenvalueVandermonde x)*
            (ENNReal.ofReal (eigenvalueVandermonde lam)*F (hermitianDiagonal lam)) := by
      congr 1
      apply setLIntegral_congr_fun (measurableSet_strictSecularInterlacing x)
      intro lam hlam
      dsimp only
      have hxpos := eigenvalueVandermonde_pos_of_strictMono x hx
      have hlpos := eigenvalueVandermonde_pos_of_strictMono lam
        (strictMono_of_strictSecularInterlacing x lam hlam)
      rw [abs_of_pos (div_pos hlpos hxpos),←mul_assoc]
      have he : ENNReal.ofReal ((eigenvalueVandermonde x)^2)*
          ENNReal.ofReal (eigenvalueVandermonde lam/eigenvalueVandermonde x) =
          ENNReal.ofReal (eigenvalueVandermonde x)*ENNReal.ofReal (eigenvalueVandermonde lam) := by
        rw [←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul hxpos.le]
        congr 1
        field_simp [hxpos.ne']
      rw [he,mul_assoc]
    _ = _ := by rw [strictSecularInterlacing_set_eq]

end CauchyMoments
end
