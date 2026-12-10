import ISDE.Finite.MatrixEigenvalueCoefficients
import HuaPickrell.Definitions
import MatrixBougerol.Equation6L2Construction

/-! The diagonal-frame contractions of the actual matrix Hua–Pickrell
equation (6) in arXiv:1707.09915v2, in the time normalization of (140)
in arXiv:2408.00717v2. -/

open Finset Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ISDE.Finite

open CauchyMoments (hermitianDiagonal)
open MatrixBougerol

variable {N : ℕ}

private theorem huaPickrell_sigma_sq (z : ℝ) :
    HuaPickrell.sigma z ^ 2 = 2 * (1 + z ^ 2) := by
  unfold HuaPickrell.sigma HuaPickrell.a
  exact Real.sq_sqrt (by positivity)

/-- On a real diagonal, the square root in equation (6) is half the
diagonal of the particle noise amplitudes. -/
theorem huaPickrell_matrixRoot_diagonal (x : Fin N → ℝ) :
    SDECoefficients.gramDiffusionRoot (hermitianDiagonal x : ComplexMatrix N) =
      (1 / 2 : ℝ) • (hermitianDiagonal (HuaPickrell.sigma ∘ x) : ComplexMatrix N) := by
  rw [SDECoefficients.gramDiffusionRoot_eq_paper _ (hermitianDiagonal x).isHermitian]
  let d : Fin N → ℂ := fun i => ((HuaPickrell.sigma (x i) / 2 : ℝ) : ℂ)
  have hd : (1 / 2 : ℝ) • (hermitianDiagonal (HuaPickrell.sigma ∘ x) : ComplexMatrix N) =
      diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [hermitianDiagonal, d, Complex.real_smul, div_eq_mul_inv, mul_comm]
    · simp [hermitianDiagonal, d, h]
  rw [hd]
  have hR : 0 ≤ diagonal d := (posSemidef_diagonal_iff.mpr fun i => by
    change (0 : ℂ) ≤ ((HuaPickrell.sigma (x i) / 2 : ℝ) : ℂ)
    exact_mod_cast (div_nonneg (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2))).nonneg
  have hD (y : Fin N → ℝ) : (hermitianDiagonal y : ComplexMatrix N) =
      diagonal (fun i => (y i : ℂ)) := rfl
  have hA : 0 ≤ (1 / 2 : ℝ) • (1 + (hermitianDiagonal x : ComplexMatrix N) ^ 2) := by
    apply smul_nonneg (by norm_num)
    apply add_nonneg zero_le_one
    rw [hD, pow_two, diagonal_mul_diagonal]
    apply (posSemidef_diagonal_iff.mpr fun i => ?_).nonneg
    exact_mod_cast (mul_self_nonneg (x i))
  apply (CFC.sqrt_eq_iff _ _ hA hR).mpr
  rw [diagonal_mul_diagonal, hD, pow_two, diagonal_mul_diagonal, ← diagonal_one,
    diagonal_add]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [diagonal_apply_eq, Matrix.smul_apply, d, Complex.real_smul]
    norm_cast
    rw [← pow_two, div_pow, huaPickrell_sigma_sq]
    ring
  · simp [diagonal_apply_ne _ h]

/-- The positive-matrix diagonal noise contraction applies to equation (6)
after replacing the diagonal by the particle noise amplitudes. -/
theorem huaPickrell_paperDiffusion_diagonal (x : Fin N → ℝ) (u : MatrixDriver N) :
    Equation6L2Construction.paperDiffusion u (hermitianDiagonal x : ComplexMatrix N) =
      (matrixNoiseLinear (matrixDirection u) (hermitianDiagonal (HuaPickrell.sigma ∘ x)) :
        ComplexMatrix N) := by
  have h : Equation6L2Construction.paperDiffusion u (hermitianDiagonal x : ComplexMatrix N) =
      SDECoefficients.diffusionDirection (matrixDirection u)
        (hermitianDiagonal x : ComplexMatrix N) :=
    (SDECoefficients.diffusionDirection_eq_paper _ _ (hermitianDiagonal x).isHermitian).symm
  rw [h, matrixNoiseLinear_coe]
  simp only [SDECoefficients.diffusionDirection, huaPickrell_matrixRoot_diagonal,
    Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- Spectral diagonal directions have independent instantaneous real
covariations and the variances prescribed by equation (140). -/
theorem huaPickrell_matrixNoiseDiagonal_covariance (x : Fin N → ℝ) (i j : Fin N) :
    (∑ u : MatrixDriver N,
      (Equation6L2Construction.paperDiffusion u (hermitianDiagonal x : ComplexMatrix N) i i).re *
      (Equation6L2Construction.paperDiffusion u (hermitianDiagonal x : ComplexMatrix N) j j).re) =
      if i = j then HuaPickrell.sigma (x i) ^ 2 else 0 := by
  simp only [huaPickrell_paperDiffusion_diagonal]
  by_cases h : i = j
  · subst j
    simpa only [ite_true, ← pow_two, Function.comp_apply] using
      sum_matrixNoiseDiagonal_re_sq (HuaPickrell.sigma ∘ x) i
  · simp only [ite_eq_right h]
    exact sum_matrixNoiseDiagonal_re_mul (HuaPickrell.sigma ∘ x) i j h

/-- The off-diagonal square sum is the numerator of the eigenvalue
Itô correction in the diagonal frame. -/
theorem huaPickrell_matrixNoiseOffDiagonal_norm_sq (x : Fin N → ℝ)
    (i j : Fin N) (hij : i ≠ j) :
    (∑ u : MatrixDriver N,
      ‖Equation6L2Construction.paperDiffusion u (hermitianDiagonal x : ComplexMatrix N) i j‖ ^ 2) =
      2 + x i ^ 2 + x j ^ 2 := by
  simp only [huaPickrell_paperDiffusion_diagonal]
  rw [sum_matrixNoiseOffDiagonal_norm_sq _ i j hij]
  simp only [Function.comp_apply, huaPickrell_sigma_sq]
  ring

/-- The diagonal-frame matrix drift contains the original trace correction. -/
theorem huaPickrell_matrixDrift_diagonal_re (s : ℂ) (x : Fin N → ℝ) (i : Fin N) :
    (SDECoefficients.drift s (hermitianDiagonal x : ComplexMatrix N) i i).re =
      (- (N : ℝ) - 2 * s.re) * x i + ∑ j, x j + 2 * s.im := by
  simp [SDECoefficients.drift, hermitianDiagonal, Matrix.smul_apply, Matrix.add_apply,
    Complex.add_re, Complex.mul_re, Matrix.trace_diagonal, Complex.re_sum]

private theorem huaPickrell_offDiagonalCorrection_eq (x : Fin N → ℝ)
    (hx : Function.Injective x) {i j : Fin N} (hij : i ≠ j) :
    (2 + x i ^ 2 + x j ^ 2) / (x i - x j) =
      2 * HuaPickrell.a (x i) / (x i - x j) - (x i + x j) := by
  have hden : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hij)
  unfold HuaPickrell.a
  field_simp
  ring

/-- At every simple real diagonal, the matrix drift and the spectral Itô
correction give the literal equation (140), in either row orientation. -/
theorem huaPickrell_matrixEigenvalueDrift_diagonal (s : ℂ) (x : Fin N → ℝ)
    (hx : Function.Injective x) (i : Fin N) :
    (SDECoefficients.drift s (hermitianDiagonal x : ComplexMatrix N) i i).re +
      (∑ j ∈ univ.erase i, (∑ u : MatrixDriver N,
        ‖Equation6L2Construction.paperDiffusion u
          (hermitianDiagonal x : ComplexMatrix N) i j‖ ^ 2) / (x i - x j)) =
      HuaPickrell.drift s N (x i) +
        ∑ j ∈ univ.erase i, 2 * HuaPickrell.a (x i) / (x i - x j) := by
  rw [huaPickrell_matrixDrift_diagonal_re]
  have hsum :
      (∑ j ∈ univ.erase i, (∑ u : MatrixDriver N,
        ‖Equation6L2Construction.paperDiffusion u
          (hermitianDiagonal x : ComplexMatrix N) i j‖ ^ 2) / (x i - x j)) =
        ∑ j ∈ univ.erase i, (2 * HuaPickrell.a (x i) / (x i - x j) - (x i + x j)) := by
    apply sum_congr rfl
    intro j hj
    have hij := (ne_of_mem_erase hj).symm
    rw [huaPickrell_matrixNoiseOffDiagonal_norm_sq x i j hij,
      huaPickrell_offDiagonalCorrection_eq x hx hij]
  rw [hsum, sum_sub_distrib]
  have hfull : (∑ j : Fin N, (x i + x j)) = (N : ℝ) * x i + ∑ j, x j := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hErase :=
    (sum_erase_add univ (fun j => x i + x j) (mem_univ i)).trans hfull
  rw [HuaPickrell.drift]
  linarith

/-- The same contraction typed directly in the companion's ascending chamber. -/
theorem huaPickrell_matrixEigenvalueDrift_eq_particleDrift (s : ℂ)
    (x : HuaPickrell.Chamber N) (hx : HuaPickrell.Strict x) (i : Fin N) :
    (SDECoefficients.drift s (hermitianDiagonal x.val : ComplexMatrix N) i i).re +
      (∑ j ∈ univ.erase i, (∑ u : MatrixDriver N,
        ‖Equation6L2Construction.paperDiffusion u
          (hermitianDiagonal x.val : ComplexMatrix N) i j‖ ^ 2) / (x.val i - x.val j)) =
      HuaPickrell.particleDrift s N i x :=
  huaPickrell_matrixEigenvalueDrift_diagonal s x.val hx.injective i

end ISDE.Finite
