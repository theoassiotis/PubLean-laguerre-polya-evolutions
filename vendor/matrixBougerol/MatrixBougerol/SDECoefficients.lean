module

public import MatrixBougerol.MatrixLipschitz
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Analytic coefficients for equation (6)

These are deterministic functions, with no SDE existence assertion.
The Gram extension agrees with the paper on all Hermitian states.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator NNReal

namespace MatrixBougerol
namespace SDECoefficients

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def gramDiffusionRoot (X : Matrix n n ℂ) : Matrix n n ℂ :=
  InverseAlgebra.noiseScale • CFC.sqrt (1 + Xᴴ * X)

theorem gramDiffusionRoot_eq_paper (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    gramDiffusionRoot X = CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) := by
  rw [gramDiffusionRoot, ← HermitianNormalization.half_gram_sqrt, hX.eq, ← pow_two]

theorem locallyLipschitz_gramDiffusionRoot : LocallyLipschitz (@gramDiffusionRoot n _ _) := by
  exact (InverseAlgebra.noiseScale • ContinuousLinearMap.id ℝ (Matrix n n ℂ)).lipschitzWith.locallyLipschitz.comp
    MatrixLipschitz.locallyLipschitz_gramSqrt

/-- A fixed matrix direction acting on the Hermitian diffusion root. -/
noncomputable def diffusionDirection (E X : Matrix n n ℂ) : Matrix n n ℂ :=
  E * gramDiffusionRoot X + gramDiffusionRoot X * Eᴴ

theorem lipschitzWith_symmetrize (E : Matrix n n ℂ) :
    LipschitzWith (2 * ‖E‖₊) (fun H : Matrix n n ℂ => E * H + H * Eᴴ) := by
  apply LipschitzWith.of_dist_le_mul
  intro H K
  simp only [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm]
  have he : E * H + H * Eᴴ - (E * K + K * Eᴴ) = E * (H - K) + (H - K) * Eᴴ := by
    simp only [mul_sub, sub_mul]
    abel
  rw [he]
  calc
    _ ≤ ‖E * (H - K)‖ + ‖(H - K) * Eᴴ‖ := norm_add_le _ _
    _ ≤ ‖E‖ * ‖H - K‖ + ‖H - K‖ * ‖Eᴴ‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by rw [← Matrix.star_eq_conjTranspose, norm_star]; ring

theorem locallyLipschitz_diffusionDirection (E : Matrix n n ℂ) :
    LocallyLipschitz (diffusionDirection E) :=
  (lipschitzWith_symmetrize E).locallyLipschitz.comp locallyLipschitz_gramDiffusionRoot

theorem diffusionDirection_eq_paper (E X : Matrix n n ℂ) (hX : X.IsHermitian) :
    diffusionDirection E X = E * CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) +
      CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) * Eᴴ := by
  rw [diffusionDirection, gramDiffusionRoot_eq_paper X hX]

theorem diffusionDirection_isHermitian (E X : Matrix n n ℂ) :
    (diffusionDirection E X).IsHermitian := by
  have hroot : (gramDiffusionRoot X).IsHermitian := by
    rw [gramDiffusionRoot, ← HermitianNormalization.half_gram_sqrt]
    exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
  show (diffusionDirection E X)ᴴ = diffusionDirection E X
  simp only [diffusionDirection, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    hroot.eq, Matrix.conjTranspose_conjTranspose, add_comm]

theorem norm_gramDiffusionRoot_le (X : Matrix n n ℂ) :
    ‖gramDiffusionRoot X‖ ≤ InverseAlgebra.noiseScale * (1 + ‖X‖) := by
  have hr : 0 ≤ InverseAlgebra.noiseScale := by dsimp [InverseAlgebra.noiseScale]; positivity
  rw [gramDiffusionRoot, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (HermitianNormalization.norm_gramSqrt_le X) hr

theorem norm_diffusionDirection_le (E X : Matrix n n ℂ) :
    ‖diffusionDirection E X‖ ≤
      (2 * ‖E‖ * InverseAlgebra.noiseScale) * (1 + ‖X‖) := by
  have hh := (lipschitzWith_symmetrize E).dist_le_mul (gramDiffusionRoot X) 0
  simp only [mul_zero, zero_mul, add_zero, dist_zero_right, NNReal.coe_mul,
    NNReal.coe_ofNat, coe_nnnorm] at hh
  calc
    _ ≤ (2 * ‖E‖) * ‖gramDiffusionRoot X‖ := hh
    _ ≤ (2 * ‖E‖) * (InverseAlgebra.noiseScale * (1 + ‖X‖)) :=
      mul_le_mul_of_nonneg_left (norm_gramDiffusionRoot_le X) (by positivity)
    _ = _ := by ring

/-- The linear part of the literal drift, viewed as a real continuous linear
map. Finite dimensionality supplies continuity of the trace term. -/
noncomputable def driftLinearMap (s : ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (((((-(Fintype.card n : ℝ) - 2 * s.re : ℝ) : ℂ) •
      (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) +
      (Matrix.traceLinearMap n ℂ ℂ).smulRight (1 : Matrix n n ℂ)).restrictScalars ℝ).toContinuousLinearMap

/-- Equation (6)'s drift, literally including the trace term. -/
noncomputable def drift (s : ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (((-(Fintype.card n : ℝ) - 2 * s.re : ℝ) : ℂ) • X +
    Matrix.trace X • (1 : Matrix n n ℂ)) +
      ((2 * s.im : ℝ) : ℂ) • (1 : Matrix n n ℂ)

theorem drift_eq_linear_add_const (s : ℂ) (X : Matrix n n ℂ) :
    drift s X = driftLinearMap (n := n) s X + ((2 * s.im : ℝ) : ℂ) • (1 : Matrix n n ℂ) := rfl

theorem lipschitzWith_drift (s : ℂ) :
    LipschitzWith ‖(driftLinearMap s : Matrix n n ℂ →L[ℝ] Matrix n n ℂ)‖₊ (drift (n := n) s) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [drift_eq_linear_add_const, drift_eq_linear_add_const, dist_add_right]
  exact (driftLinearMap s).lipschitzWith.dist_le_mul X Y

theorem norm_affine_le (L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) (c X : Matrix n n ℂ) :
    ‖L X + c‖ ≤ ‖L‖ * ‖X‖ + ‖c‖ :=
  (norm_add_le _ _).trans (add_le_add (L.le_opNorm X) le_rfl)

theorem norm_drift_le (s : ℂ) (X : Matrix n n ℂ) :
    ‖drift s X‖ ≤ ‖(driftLinearMap s : Matrix n n ℂ →L[ℝ] Matrix n n ℂ)‖ * ‖X‖ +
      ‖((2 * s.im : ℝ) : ℂ) • (1 : Matrix n n ℂ)‖ := by
  rw [drift_eq_linear_add_const]
  exact norm_affine_le (driftLinearMap s) _ X

noncomputable def symmetrizeFamilyLinear {ι : Type*} [Fintype ι] (E : ι → Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] (ι → Matrix n n ℂ) :=
  ContinuousLinearMap.pi fun a => (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)) (E a) +
    (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip (E a)ᴴ

/-- Local Lipschitz regularity of the entire finite family, with its actual
supremum norm, not merely separate assertions about individual directions. -/
theorem locallyLipschitz_diffusionFamily {ι : Type*} [Fintype ι] (E : ι → Matrix n n ℂ) :
    LocallyLipschitz (fun X : Matrix n n ℂ => fun a => diffusionDirection (E a) X) :=
  (symmetrizeFamilyLinear E).lipschitzWith.locallyLipschitz.comp locallyLipschitz_gramDiffusionRoot

theorem norm_diffusionFamily_le {ι : Type*} [Fintype ι] (E : ι → Matrix n n ℂ) (X : Matrix n n ℂ) :
    ‖fun a => diffusionDirection (E a) X‖ ≤
      (‖symmetrizeFamilyLinear E‖ * InverseAlgebra.noiseScale) * (1 + ‖X‖) := by
  have hh : ‖symmetrizeFamilyLinear E (gramDiffusionRoot X)‖ ≤
      ‖symmetrizeFamilyLinear E‖ * ‖gramDiffusionRoot X‖ :=
    (symmetrizeFamilyLinear E).le_opNorm _
  exact hh.trans (by
    calc
      _ ≤ ‖symmetrizeFamilyLinear E‖ * (InverseAlgebra.noiseScale * (1 + ‖X‖)) :=
        mul_le_mul_of_nonneg_left (norm_gramDiffusionRoot_le X) (norm_nonneg _)
      _ = _ := by ring)

theorem drift_isHermitian (s : ℂ) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (drift s X).IsHermitian := by
  have ht : IsSelfAdjoint (Matrix.trace X) := by
    show star (Matrix.trace X) = Matrix.trace X
    rw [← Matrix.trace_conjTranspose, hX.eq]
  exact ((hX.smul (by simp [IsSelfAdjoint])).add (Matrix.isHermitian_one.smul ht)).add
    (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))

end SDECoefficients
end MatrixBougerol
