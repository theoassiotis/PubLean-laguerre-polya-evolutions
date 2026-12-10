module

public import MatrixBougerol.HermitianNormalization
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-! # Quantitative estimates for the matrix square root away from zero -/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator NNReal

namespace MatrixBougerol
namespace MatrixLipschitz

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem real_smul_nonneg {r : ℝ} {A : Matrix n n ℂ} (hr : 0 ≤ r) (hA : 0 ≤ A) :
    0 ≤ r • A := (hA.posSemidef.smul hr).nonneg

omit [Fintype n] [DecidableEq n] in
theorem real_smul_mono {r : ℝ} {A B : Matrix n n ℂ} (hr : 0 ≤ r) (hAB : A ≤ B) :
    r • A ≤ r • B := by
  apply sub_nonneg.mp
  simpa only [smul_sub] using real_smul_nonneg hr (sub_nonneg.mpr hAB)

theorem square_shift (S : Matrix n n ℂ) (t : ℝ) :
    (S + t • (1 : Matrix n n ℂ)) ^ 2 = S * S + (2 * t) • S + (t * t) • (1 : Matrix n n ℂ) := by
  simp only [pow_two, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, smul_smul]
  rw [two_mul, add_smul]
  abel

/-- Order comparison for square roots, with a linear rather than Hölder
increment when the lower matrix is bounded below by I. -/
theorem sqrt_le_shift {A B : Matrix n n ℂ} {d : ℝ}
    (hB : 1 ≤ B) (hd : 0 ≤ d) (hAB : A ≤ B + d • (1 : Matrix n n ℂ)) :
    CFC.sqrt A ≤ CFC.sqrt B + (d / 2) • (1 : Matrix n n ℂ) := by
  have hB0 : 0 ≤ B := (Matrix.PosSemidef.one.nonneg).trans hB
  have hS1 : (1 : Matrix n n ℂ) ≤ CFC.sqrt B := by
    simpa only [CFC.sqrt_one] using CFC.monotone_sqrt hB
  have hinc : d • (1 : Matrix n n ℂ) ≤ d • CFC.sqrt B := real_smul_mono hd hS1
  have htail : 0 ≤ ((d / 2) * (d / 2)) • (1 : Matrix n n ℂ) :=
    real_smul_nonneg (by positivity) Matrix.PosSemidef.one.nonneg
  have hsq : B + d • (1 : Matrix n n ℂ) ≤
      (CFC.sqrt B + (d / 2) • (1 : Matrix n n ℂ)) ^ 2 := by
    rw [square_shift, CFC.sqrt_mul_sqrt_self B hB0,
      show 2 * (d / 2) = d by ring]
    simpa only [add_comm] using (add_le_add_left hinc B).trans (le_add_of_nonneg_right htail)
  have hS0 : 0 ≤ CFC.sqrt B + (d / 2) • (1 : Matrix n n ℂ) :=
    add_nonneg (CFC.sqrt_nonneg B) (real_smul_nonneg (by positivity) Matrix.PosSemidef.one.nonneg)
  simpa only [CFC.sqrt_sq _ hS0] using CFC.monotone_sqrt (hAB.trans hsq)

theorem norm_real_smul_one_le (r : ℝ) : ‖r • (1 : Matrix n n ℂ)‖ ≤ |r| := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simp
  rw [norm_smul, Real.norm_eq_abs]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (abs_nonneg r)

/-- Operator-norm Lipschitz estimate for square roots on matrices ≥ I.
No commutation, simple spectrum or dimension-dependent constant is needed. -/
theorem norm_sqrt_sub_sqrt_le {A B : Matrix n n ℂ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ ‖A - B‖ / 2 := by
  have hA0 : 0 ≤ A := Matrix.PosSemidef.one.nonneg.trans hA
  have hB0 : 0 ≤ B := Matrix.PosSemidef.one.nonneg.trans hB
  have hab : A ≤ B + ‖A - B‖ • (1 : Matrix n n ℂ) := by
    have hh := IsSelfAdjoint.le_algebraMap_norm_self (A - B)
      (hA0.isSelfAdjoint.sub hB0.isSelfAdjoint)
    rw [Algebra.algebraMap_eq_smul_one] at hh
    simpa only [add_comm] using sub_le_iff_le_add.mp hh
  have hba : B ≤ A + ‖A - B‖ • (1 : Matrix n n ℂ) := by
    have hh := IsSelfAdjoint.le_algebraMap_norm_self (B - A)
      (hB0.isSelfAdjoint.sub hA0.isSelfAdjoint)
    rw [Algebra.algebraMap_eq_smul_one, norm_sub_rev] at hh
    simpa only [add_comm] using sub_le_iff_le_add.mp hh
  have hu : CFC.sqrt A - CFC.sqrt B ≤ (‖A - B‖ / 2) • (1 : Matrix n n ℂ) := by
    apply sub_le_iff_le_add.mpr
    simpa only [add_comm] using sqrt_le_shift hB (norm_nonneg _) hab
  have hl : -((‖A - B‖ / 2) • (1 : Matrix n n ℂ)) ≤ CFC.sqrt A - CFC.sqrt B := by
    rw [neg_le_sub_iff_le_add]
    simpa only [add_comm] using sqrt_le_shift hA (norm_nonneg _) hba
  have hnorm := IsSelfAdjoint.norm_le_max_of_le_of_le hl hu
    ((CFC.sqrt_nonneg A).isSelfAdjoint.sub (CFC.sqrt_nonneg B).isSelfAdjoint)
  apply hnorm.trans
  rw [norm_neg, max_self]
  exact (norm_real_smul_one_le _).trans_eq (abs_of_nonneg (by positivity))

theorem norm_gram_sub_le (X Y : Matrix n n ℂ) :
    ‖(1 + Xᴴ * X) - (1 + Yᴴ * Y)‖ ≤ (‖X‖ + ‖Y‖) * ‖X - Y‖ := by
  have he : (1 + Xᴴ * X) - (1 + Yᴴ * Y) = Xᴴ * (X - Y) + (Xᴴ - Yᴴ) * Y := by
    noncomm_ring
  rw [he]
  calc
    _ ≤ ‖Xᴴ * (X - Y)‖ + ‖(Xᴴ - Yᴴ) * Y‖ := norm_add_le _ _
    _ ≤ ‖Xᴴ‖ * ‖X - Y‖ + ‖Xᴴ - Yᴴ‖ * ‖Y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by
      rw [← Matrix.conjTranspose_sub, ← Matrix.star_eq_conjTranspose X,
        ← Matrix.star_eq_conjTranspose (X - Y), norm_star, norm_star]
      ring

theorem norm_gramSqrt_sub_le (X Y : Matrix n n ℂ) :
    ‖CFC.sqrt (1 + Xᴴ * X) - CFC.sqrt (1 + Yᴴ * Y)‖ ≤
      ((‖X‖ + ‖Y‖) / 2) * ‖X - Y‖ := by
  have hX : (1 : Matrix n n ℂ) ≤ 1 + Xᴴ * X :=
    le_add_of_nonneg_right (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hY : (1 : Matrix n n ℂ) ≤ 1 + Yᴴ * Y :=
    le_add_of_nonneg_right (Matrix.posSemidef_conjTranspose_mul_self Y).nonneg
  calc
    _ ≤ ‖(1 + Xᴴ * X) - (1 + Yᴴ * Y)‖ / 2 := norm_sqrt_sub_sqrt_le hX hY
    _ ≤ ((‖X‖ + ‖Y‖) * ‖X - Y‖) / 2 := div_le_div_of_nonneg_right (norm_gram_sub_le X Y) (by norm_num)
    _ = _ := by ring

/-- The Gram square root is Lipschitz on each norm ball, with explicit
constant equal to the ball radius. -/
theorem lipschitzOnWith_gramSqrt (R : ℝ≥0) :
    LipschitzOnWith R (fun X : Matrix n n ℂ => CFC.sqrt (1 + Xᴴ * X))
      (Metric.closedBall 0 R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro X hX Y hY
  simp only [dist_eq_norm]
  have hx : ‖X‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hX
  have hy : ‖Y‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hY
  have hc : (‖X‖ + ‖Y‖) / 2 ≤ (R : ℝ) := by linarith only [hx, hy]
  exact (norm_gramSqrt_sub_le X Y).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg (X - Y)))

theorem locallyLipschitz_gramSqrt :
    LocallyLipschitz (fun X : Matrix n n ℂ => CFC.sqrt (1 + Xᴴ * X)) := by
  intro X
  let R : ℝ≥0 := ⟨‖X‖ + 1, by positivity⟩
  refine ⟨R, Metric.closedBall 0 (R : ℝ), Metric.closedBall_mem_nhds_of_mem ?_, lipschitzOnWith_gramSqrt R⟩
  change dist X 0 < ‖X‖ + 1
  rw [dist_zero_right]
  linarith

end MatrixLipschitz
end MatrixBougerol
