/- Exact phase reduction of class functions on actual Hermitian borders. -/
module
public import CauchyMoments.HermitianConjugation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Radial reduction of an actual Hermitian class function

A literal diagonal unitary phase sends the vector of real norms to the actual
complex border and fixes its real diagonal lower block under conjugation.
The proved block covariance therefore removes all border phases from every
Hermitian class function, with no spectral pushforward premise.

Square roots of the actual squared radii give a continuous radial border map.
The exact product complex-Lebesgue phase integration then yields the factor
`pi^n` on the positive real orthant. These are changes of variables on actual
border entries, independently of the later secular-variable transport.
-/

public section
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
namespace CauchyMoments

/-- The unit complex phase, with value one at zero. -/
@[expose] def complexBorderPhase (z : ℂ) : ℂ :=
  if z=0 then 1 else z/(‖z‖:ℂ)

theorem complexBorderPhase_norm (z : ℂ) : ‖complexBorderPhase z‖=1 := by
  by_cases hz : z=0
  · simp [complexBorderPhase,hz]
  · rw [complexBorderPhase,ite_eq_right hz,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      div_self (norm_ne_zero_iff.mpr hz)]

theorem complexBorderPhase_star_mul (z : ℂ) : star (complexBorderPhase z)*complexBorderPhase z=1 := by
  change (starRingEnd ℂ) (complexBorderPhase z)*complexBorderPhase z=1
  rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,complexBorderPhase_norm]
  norm_num

theorem complexBorderPhase_mul_norm (z : ℂ) : complexBorderPhase z*(‖z‖:ℂ)=z := by
  by_cases hz : z=0
  · simp [complexBorderPhase,hz]
  · rw [complexBorderPhase,ite_eq_right hz,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

/-- Diagonal unitary carrying the real norm vector to the actual complex border. -/
@[expose] def complexBorderPhaseUnitary {n : ℕ} (z : Fin n → ℂ) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal (fun i => complexBorderPhase (z i)),by
    rw [Matrix.diagonal_mem_unitary]
    constructor
    · funext i
      exact complexBorderPhase_star_mul (z i)
    · funext i
      change complexBorderPhase (z i)*star (complexBorderPhase (z i))=1
      rw [mul_comm]
      exact complexBorderPhase_star_mul (z i)⟩

theorem complexBorderPhaseUnitary_mulVec {n : ℕ} (z : Fin n → ℂ) :
    (complexBorderPhaseUnitary z : Matrix (Fin n) (Fin n) ℂ).mulVec
      (fun i => (‖z i‖:ℂ))=z := by
  funext i
  rw [complexBorderPhaseUnitary,Matrix.mulVec_diagonal]
  exact complexBorderPhase_mul_norm (z i)

theorem complexBorderPhaseUnitary_conjugate_diagonal {n : ℕ} (z : Fin n → ℂ) (x : Fin n → ℝ) :
    hermitianConjugate (complexBorderPhaseUnitary z) (hermitianDiagonal x)=hermitianDiagonal x := by
  apply Subtype.ext
  change Matrix.diagonal (fun i => complexBorderPhase (z i))*Matrix.diagonal (fun i => (x i:ℂ))*
      star (Matrix.diagonal (fun i => complexBorderPhase (z i)))=Matrix.diagonal (fun i => (x i:ℂ))
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  change complexBorderPhase (z i)*(x i:ℂ)*star (complexBorderPhase (z i))=(x i:ℂ)
  rw [show complexBorderPhase (z i)*(x i:ℂ)*star (complexBorderPhase (z i)) =
    (x i:ℂ)*(star (complexBorderPhase (z i))*complexBorderPhase (z i)) by ring,
    complexBorderPhase_star_mul,mul_one]

/-- Every actual Hermitian class function is radial in the complex border
when its fixed lower block is real diagonal. -/
theorem HermitianClassFunction.border_eq_norm {n : ℕ} {E : Type*}
    {F : HermitianMatrix (n+1) → E} (hF : HermitianClassFunction F)
    (x : Fin n → ℝ) (a : ℝ) (z : Fin n → ℂ) :
    F (hermitianBorder (hermitianDiagonal x) a z)=
      F (hermitianBorder (hermitianDiagonal x) a (fun i => (‖z i‖:ℂ))) := by
  have hc := hermitianBorder_conjugate (complexBorderPhaseUnitary z)
    (hermitianDiagonal x) a (fun i => (‖z i‖:ℂ))
  rw [complexBorderPhaseUnitary_conjugate_diagonal,complexBorderPhaseUnitary_mulVec] at hc
  rw [hc]
  exact hF (hermitianBorderUnitary (complexBorderPhaseUnitary z)) _

/-- The actual radial border matrix, formed from square roots of real radii. -/
@[expose] def hermitianRadialBorder {n : ℕ} (x : Fin n → ℝ) (a : ℝ) (r : Fin n → ℝ) :
    HermitianMatrix (n+1) :=
  hermitianBorder (hermitianDiagonal x) a (fun i => (Real.sqrt (r i):ℂ))

theorem continuous_hermitianRadialBorder {n : ℕ} (x : Fin n → ℝ) :
    Continuous (fun ar : ℝ × (Fin n → ℝ) => hermitianRadialBorder x ar.1 ar.2) := by
  change Continuous (fun ar : ℝ × (Fin n → ℝ) =>
    (hermitianBorderEquiv n).symm (hermitianDiagonal x,(ar.1,fun i => (Real.sqrt (ar.2 i):ℂ))))
  apply (hermitianBorderEquiv n).symm.toContinuousLinearEquiv.continuous.comp
  fun_prop

theorem measurable_hermitianRadialBorder {n : ℕ} (x : Fin n → ℝ) :
    Measurable (fun ar : ℝ × (Fin n → ℝ) => hermitianRadialBorder x ar.1 ar.2) :=
  (continuous_hermitianRadialBorder x).measurable

theorem HermitianClassFunction.border_eq_squaredRadii {n : ℕ} {E : Type*}
    {F : HermitianMatrix (n+1) → E} (hF : HermitianClassFunction F)
    (x : Fin n → ℝ) (a : ℝ) (z : Fin n → ℂ) :
    F (hermitianBorder (hermitianDiagonal x) a z)=
      F (hermitianRadialBorder x a (complexSquaredRadii z)) := by
  rw [hF.border_eq_norm x a z]
  congr 1
  unfold hermitianRadialBorder complexSquaredRadii
  congr 1
  funext i
  rw [Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

/-- Exact phase integration for an actual measurable nonnegative Hermitian
class function over a fixed real diagonal lower block. -/
theorem hermitianBorderIntegral_diagonal_eq_radial {n : ℕ}
    (F : HermitianMatrix (n+1) → ℝ≥0∞) (hF : Measurable F) (hclass : HermitianClassFunction F)
    (x : Fin n → ℝ) :
    hermitianBorderIntegral F (hermitianDiagonal x) =
      (ENNReal.ofReal Real.pi)^n *
        ∫⁻ a : ℝ, ∫⁻ r : Fin n → ℝ in Set.univ.pi (fun _ : Fin n => Set.Ioi (0:ℝ)),
          F (hermitianRadialBorder x a r) := by
  unfold hermitianBorderIntegral
  simp_rw [hclass.border_eq_squaredRadii x]
  exact lintegral_real_complexSquaredRadii n
    (fun ar => F (hermitianRadialBorder x ar.1 ar.2))
    (hF.comp (measurable_hermitianRadialBorder x))

end CauchyMoments
end
