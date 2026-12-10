module

public import MatrixBougerol.ChamberDensity
public import CauchyMoments.GeneralizedCauchyEnsemble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite complex-parameter Hua–Pickrell eigenvalue integrability

The literal eigenvalue weight from equation (5) has finite, strictly positive
integral throughout `Re(s)>-1/2`. The real-parameter normalization is imported
from the private Cauchy project; bounded exponential tilting supplies the
general complex parameter. These results concern labeled eigenvalues, before
the ordered-chamber and Hermitian-matrix transport steps.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace MatrixBougerol
namespace HuaPickrellIntegrability

open ChamberDensity

theorem scalarWeight_ofReal (a : ℝ) (N : ℕ) (x : ℝ) :
    scalarWeight (a : ℂ) N x = CauchyMoments.cauchyWeight (a + (N : ℝ)) x := by
  simp only [scalarWeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_mul, Real.exp_zero, mul_one, CauchyMoments.cauchyWeight]
  congr 1
  ring

/-- The real specialization uses the actual normalized labeled Cauchy law. -/
theorem eigenvalueWeight_ofReal_eq_cauchyDensity (a : ℝ) (N : ℕ)
    (ha : (-1 / 2 : ℝ) < a) (x : Fin N → ℝ) :
    eigenvalueWeight (a : ℂ) N x =
      CauchyMoments.generalizedCauchyEigenvalueNormalizer a N ha *
        CauchyMoments.generalizedCauchyEigenvalueDensity a N ha x := by
  simp only [eigenvalueWeight, scalarWeight_ofReal,
    CauchyMoments.generalizedCauchyEigenvalueDensity,
    vandermonde, CauchyMoments.eigenvalueVandermonde]
  field_simp [(CauchyMoments.generalizedCauchyEigenvalueNormalizer_pos a N ha).ne']

theorem integrable_eigenvalueWeight_ofReal (a : ℝ) (N : ℕ)
    (ha : (-1 / 2 : ℝ) < a) : Integrable (eigenvalueWeight (a : ℂ) N) := by
  have hi := (CauchyMoments.integrable_generalizedCauchyEigenvalueDensity a N ha).const_mul
    (CauchyMoments.generalizedCauchyEigenvalueNormalizer a N ha)
  exact hi.congr (Filter.Eventually.of_forall fun x =>
    (eigenvalueWeight_ofReal_eq_cauchyDensity a N ha x).symm)

theorem integral_eigenvalueWeight_ofReal (a : ℝ) (N : ℕ)
    (ha : (-1 / 2 : ℝ) < a) :
    (∫ x : Fin N → ℝ, eigenvalueWeight (a : ℂ) N x) =
      CauchyMoments.generalizedCauchyEigenvalueNormalizer a N ha := by
  simp_rw [eigenvalueWeight_ofReal_eq_cauchyDensity a N ha]
  rw [integral_const_mul, CauchyMoments.integral_generalizedCauchyEigenvalueDensity,
    mul_one]

/-- The inverse exponential tilt has the same uniform bound. -/
theorem scalarWeight_ofReal_re_le (s : ℂ) (N : ℕ) (x : ℝ) :
    scalarWeight (s.re : ℂ) N x ≤
      Real.exp (|s.im| * Real.pi) * scalarWeight s N x := by
  have ha : |Real.arctan x| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  have hb : -(2 * s.im * Real.arctan x) ≤ |s.im| * Real.pi := by
    calc
      _ ≤ |2 * s.im * Real.arctan x| := neg_le_abs _
      _ = 2 * |s.im| * |Real.arctan x| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |s.im| * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by ring
  have he : Real.exp (-(2 * s.im * Real.arctan x)) * scalarWeight s N x =
      scalarWeight (s.re : ℂ) N x := by
    simp only [scalarWeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, Real.exp_zero, mul_one]
    calc
      _ = (1 + x ^ 2) ^ (-s.re - (N : ℝ)) *
          (Real.exp (-(2 * s.im * Real.arctan x)) *
            Real.exp (2 * s.im * Real.arctan x)) := by ring
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb)
    (scalarWeight_pos s N x).le
  rw [he] at h
  exact h

theorem eigenvalueWeight_le_real (s : ℂ) (N : ℕ) (x : Fin N → ℝ) :
    eigenvalueWeight s N x ≤
      Real.exp (|s.im| * Real.pi) ^ N * eigenvalueWeight (s.re : ℂ) N x := by
  have hp : (∏ i : Fin N, scalarWeight s N (x i)) ≤
      ∏ i : Fin N, Real.exp (|s.im| * Real.pi) * scalarWeight (s.re : ℂ) N (x i) := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact (scalarWeight_pos s N (x i)).le
    · intro i _
      simpa only [scalarWeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_mul, Real.exp_zero, mul_one] using scalarWeight_le s N (x i)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hp
  calc
    _ ≤ vandermonde x ^ 2 *
        (Real.exp (|s.im| * Real.pi) ^ N * ∏ i : Fin N, scalarWeight (s.re : ℂ) N (x i)) :=
      mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := by dsimp only [eigenvalueWeight]; ring

theorem eigenvalueWeight_real_le (s : ℂ) (N : ℕ) (x : Fin N → ℝ) :
    eigenvalueWeight (s.re : ℂ) N x ≤
      Real.exp (|s.im| * Real.pi) ^ N * eigenvalueWeight s N x := by
  have hp : (∏ i : Fin N, scalarWeight (s.re : ℂ) N (x i)) ≤
      ∏ i : Fin N, Real.exp (|s.im| * Real.pi) * scalarWeight s N (x i) := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact (scalarWeight_pos (s.re : ℂ) N (x i)).le
    · intro i _
      exact scalarWeight_ofReal_re_le s N (x i)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hp
  calc
    _ ≤ vandermonde x ^ 2 *
        (Real.exp (|s.im| * Real.pi) ^ N * ∏ i : Fin N, scalarWeight s N (x i)) :=
      mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := by dsimp only [eigenvalueWeight]; ring

/-- Full complex-parameter integrability for the literal equation-(5) body. -/
theorem integrable_eigenvalueWeight (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) : Integrable (eigenvalueWeight s N) := by
  have hi := (integrable_eigenvalueWeight_ofReal s.re N hs).const_mul
    (Real.exp (|s.im| * Real.pi) ^ N)
  apply hi.mono' (continuous_eigenvalueWeight s N).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (eigenvalueWeight_nonneg s N x)]
    exact eigenvalueWeight_le_real s N x

/-- Positive mass follows from the lower tilt bound, without a supplied
normalization or positivity assumption. -/
theorem integral_eigenvalueWeight_pos (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) :
    0 < ∫ x : Fin N → ℝ, eigenvalueWeight s N x := by
  have hc : 0 < Real.exp (|s.im| * Real.pi) ^ N := pow_pos (Real.exp_pos _) _
  have hr : 0 < ∫ x : Fin N → ℝ, eigenvalueWeight (s.re : ℂ) N x := by
    rw [integral_eigenvalueWeight_ofReal s.re N hs]
    exact CauchyMoments.generalizedCauchyEigenvalueNormalizer_pos s.re N hs
  have hb := integral_mono (integrable_eigenvalueWeight_ofReal s.re N hs)
    ((integrable_eigenvalueWeight s N hs).const_mul (Real.exp (|s.im| * Real.pi) ^ N))
    (eigenvalueWeight_real_le s N)
  rw [integral_const_mul] at hb
  exact (mul_pos_iff_of_pos_left hc).mp (hr.trans_le hb)

end HuaPickrellIntegrability
end MatrixBougerol
