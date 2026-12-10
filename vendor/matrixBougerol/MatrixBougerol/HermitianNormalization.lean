module

public import MatrixBougerol.CoordinateCovariance
public import MatrixBougerol.InverseAlgebra
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Normalizing the matrix noise in Proposition 2.3

The inverse square root below is defined by Mathlib's continuous functional
calculus and nonsingular matrix inverse. Its positivity and invertibility
are proved on the entire carrier. For Hermitian `X` it is exactly the
paper's `(I + X^2)^(-1/2)`. This is a deterministic coefficient calculation;
it does not invoke Lévy characterization or construct stochastic processes.
-/

@[expose] public section

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace MatrixBougerol
namespace HermitianNormalization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A globally well-defined Gram inverse square root. Its defining matrix is
positive definite for every complex `X`, including non-Hermitian `X`. -/
noncomputable def gramInverseSqrt (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (CFC.sqrt (1 + Xᴴ * X))⁻¹

theorem gram_posDef (X : Matrix n n ℂ) : (1 + Xᴴ * X).PosDef :=
  Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self X)

theorem gramSqrt_isUnit (X : Matrix n n ℂ) : IsUnit (CFC.sqrt (1 + Xᴴ * X)) := by
  exact (CFC.isUnit_sqrt_iff _ (gram_posDef X).posSemidef.nonneg).mpr (gram_posDef X).isUnit

theorem gramInverseSqrt_posSemidef (X : Matrix n n ℂ) : (gramInverseSqrt X).PosSemidef := by
  exact (CFC.sqrt_nonneg (1 + Xᴴ * X)).posSemidef.inv

theorem gramInverseSqrt_isHermitian (X : Matrix n n ℂ) : (gramInverseSqrt X).IsHermitian :=
  (gramInverseSqrt_posSemidef X).isHermitian

theorem gramInverseSqrt_mul_sqrt (X : Matrix n n ℂ) :
    gramInverseSqrt X * CFC.sqrt (1 + Xᴴ * X) = 1 := by
  let _ := (gramSqrt_isUnit X).invertible
  exact Matrix.inv_mul_of_invertible _

/-- The exact square-root identity, not an assumed whitening relation. -/
theorem gram_whitening (X : Matrix n n ℂ) :
    (gramInverseSqrt X)ᴴ * (1 + Xᴴ * X) * gramInverseSqrt X = 1 := by
  rw [(gramInverseSqrt_isHermitian X).eq]
  dsimp only [gramInverseSqrt]
  let S := CFC.sqrt (1 + Xᴴ * X)
  let _ : Invertible S := (gramSqrt_isUnit X).invertible
  have hs : S * S = 1 + Xᴴ * X :=
    CFC.sqrt_mul_sqrt_self _ (gram_posDef X).posSemidef.nonneg
  change S⁻¹ * (1 + Xᴴ * X) * S⁻¹ = 1
  calc
    _ = S⁻¹ * (S * S) * S⁻¹ := congrArg (fun A => S⁻¹ * A * S⁻¹) hs.symm
    _ = 1 := by
      rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
        Matrix.mul_inv_of_invertible]

/-- The two right multipliers in the proposed Gamma have total Gram matrix I. -/
theorem combined_gram (X : Matrix n n ℂ) :
    (-X * gramInverseSqrt X)ᴴ * (-X * gramInverseSqrt X) +
      (gramInverseSqrt X)ᴴ * gramInverseSqrt X = 1 := by
  calc
    _ = (gramInverseSqrt X)ᴴ * (1 + Xᴴ * X) * gramInverseSqrt X := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg]
      noncomm_ring
    _ = 1 := gram_whitening X

/-- On the paper's Hermitian carrier, this is precisely the prescribed
inverse square root of I + X^2. -/
theorem gramInverseSqrt_eq_of_isHermitian (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    gramInverseSqrt X = (CFC.sqrt (1 + X ^ 2))⁻¹ := by
  simp only [gramInverseSqrt, hX.eq, pow_two]

/-- The positive square root in equation (6) carries exactly the scale
`1/sqrt(2)`, proved by the positive-square-root uniqueness theorem. -/
theorem half_gram_sqrt (X : Matrix n n ℂ) :
    CFC.sqrt ((1 / 2 : ℝ) • (1 + Xᴴ * X)) =
      InverseAlgebra.noiseScale • CFC.sqrt (1 + Xᴴ * X) := by
  have hr : 0 ≤ InverseAlgebra.noiseScale := by
    dsimp only [InverseAlgebra.noiseScale]
    positivity
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      CFC.sqrt_mul_sqrt_self _ (gram_posDef X).posSemidef.nonneg]
    congr 1
    calc
      _ = (2 * InverseAlgebra.noiseScale ^ 2) / 2 := by ring
      _ = 1 / 2 := by rw [InverseAlgebra.twice_noiseScale_sq]
  · exact ((CFC.sqrt_nonneg _).posSemidef.smul hr).nonneg

/-- Deterministic noise coefficients for `dGamma = (-dW X + dB) (I+X*X)^(-1/2)`.
For Hermitian X this is the expression in Proposition 2.3, after cancellation
of the two factors sqrt(2). The two drivers occupy disjoint coordinate sets. -/
noncomputable def gammaDirection (X : Matrix n n ℂ)
    (a : (n × n × Bool) ⊕ (n × n × Bool)) : Matrix n n ℂ :=
  CoordinateCovariance.combinedDirection (-X * gramInverseSqrt X) (gramInverseSqrt X) a

theorem gamma_bilinear (X : Matrix n n ℂ) (i j k l : n) :
    ∑ a, gammaDirection X a i j * gammaDirection X a k l = 0 :=
  CoordinateCovariance.combined_bilinear _ _ i j k l

/-- Multiplying the normalized Gamma coefficient back by sqrt(I+X*X)
recovers precisely the original W/B coefficient, with its minus sign. -/
theorem gamma_mul_sqrt (X : Matrix n n ℂ)
    (a : (n × n × Bool) ⊕ (n × n × Bool)) :
    gammaDirection X a * CFC.sqrt (1 + Xᴴ * X) =
      a.elim (fun b => -(NoiseAlgebra.direction b * X)) NoiseAlgebra.direction := by
  cases a <;>
    simp only [gammaDirection, CoordinateCovariance.combinedDirection, Sum.elim_inl,
      Sum.elim_inr, Matrix.mul_assoc, gramInverseSqrt_mul_sqrt, Matrix.mul_one,
      Matrix.mul_neg]

/-- Exact equation-(6) diffusion scaling, after recovering the original
coefficient. On Hermitian X, replace X*X by X^2 using `IsHermitian.eq`. -/
theorem gamma_mul_half_gram_sqrt (X : Matrix n n ℂ)
    (a : (n × n × Bool) ⊕ (n × n × Bool)) :
    gammaDirection X a * CFC.sqrt ((1 / 2 : ℝ) • (1 + Xᴴ * X)) =
      InverseAlgebra.noiseScale •
        a.elim (fun b => -(NoiseAlgebra.direction b * X)) NoiseAlgebra.direction := by
  rw [half_gram_sqrt, Matrix.mul_smul, gamma_mul_sqrt]

/-- The paper's exact Hermitian diffusion coefficient sqrt((I+X^2)/2). -/
theorem gamma_mul_paper_diffusionSqrt (X : Matrix n n ℂ) (hX : X.IsHermitian)
    (a : (n × n × Bool) ⊕ (n × n × Bool)) :
    gammaDirection X a * CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) =
      InverseAlgebra.noiseScale •
        a.elim (fun b => -(NoiseAlgebra.direction b * X)) NoiseAlgebra.direction := by
  simpa only [hX.eq, pow_two] using gamma_mul_half_gram_sqrt X a

/-- The symmetrized diffusion in equation (6) recovers the original
W/B-driven Hermitian noise, in every real coordinate direction. -/
theorem gamma_symmetrized_reconstruction (X : Matrix n n ℂ) (hX : X.IsHermitian)
    (a : (n × n × Bool) ⊕ (n × n × Bool)) :
    gammaDirection X a * CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) +
      CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) * (gammaDirection X a)ᴴ =
      InverseAlgebra.noiseScale •
        (a.elim (fun b => -(NoiseAlgebra.direction b * X)) NoiseAlgebra.direction +
          (a.elim (fun b => -(NoiseAlgebra.direction b * X)) NoiseAlgebra.direction)ᴴ) := by
  have hH : (CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2))).IsHermitian :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have h1 := gamma_mul_paper_diffusionSqrt X hX a
  have h2 := congrArg Matrix.conjTranspose h1
  simp only [Matrix.conjTranspose_mul, hH.eq, Matrix.conjTranspose_smul, star_trivial] at h2
  rw [h1, h2, smul_add]

/-- Full entrywise complex covariance: factor 2, independent rows and columns.
This is an identity of finite coefficient sums, not yet quadratic covariation
of stochastic integrals. -/
theorem gamma_sesquilinear (X : Matrix n n ℂ) (i j k l : n) :
    ∑ a, gammaDirection X a i j * star (gammaDirection X a k l) =
      if i = k ∧ j = l then 2 else 0 := by
  change (∑ a, CoordinateCovariance.combinedDirection _ _ a i j *
    star (CoordinateCovariance.combinedDirection _ _ a k l)) = _
  rw [CoordinateCovariance.combined_sesquilinear, combined_gram]
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l
      simp
    · have hlj : l ≠ j := Ne.symm hjl
      simp [hjl, hlj]
  · simp [hik]

section Continuity

open scoped Matrix.Norms.L2Operator

/-- The Gram square root is continuous on the entire complex matrix space. -/
theorem continuous_gramSqrt : Continuous (fun X : Matrix n n ℂ => CFC.sqrt (1 + Xᴴ * X)) := by
  apply CFC.continuousOn_sqrt.comp_continuous
  · fun_prop
  · intro X
    exact (gram_posDef X).posSemidef.nonneg

/-- No singular locus is removed from the normalizer's domain. Positivity of
I+X*X supplies invertibility at every state. -/
theorem continuous_gramInverseSqrt : Continuous (@gramInverseSqrt n _ _) := by
  have he : gramInverseSqrt = fun X : Matrix n n ℂ => Ring.inverse (CFC.sqrt (1 + Xᴴ * X)) := by
    funext X
    exact Matrix.nonsing_inv_eq_ringInverse _
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro X
  obtain ⟨u, hu⟩ := gramSqrt_isUnit X
  have hi := NormedRing.inverse_continuousAt u
  rw [hu] at hi
  exact hi.comp (f := fun Y : Matrix n n ℂ => CFC.sqrt (1 + Yᴴ * Y))
    continuous_gramSqrt.continuousAt

theorem continuous_gammaDirection (a : (n × n × Bool) ⊕ (n × n × Bool)) :
    Continuous (fun X : Matrix n n ℂ => gammaDirection X a) := by
  cases a with
  | inl b => exact continuous_const.mul (continuous_neg.mul continuous_gramInverseSqrt)
  | inr b => exact continuous_const.mul continuous_gramInverseSqrt

/-- Linear growth in the operator norm, uniformly in the matrix dimension. -/
theorem norm_gramSqrt_le (X : Matrix n n ℂ) :
    ‖CFC.sqrt (1 + Xᴴ * X)‖ ≤ 1 + ‖X‖ := by
  rw [CFC.norm_sqrt _ (gram_posDef X).posSemidef.nonneg,
    Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ 1 + ‖X‖)]
  have hx : ‖Xᴴ‖ = ‖X‖ := by
    simpa only [Matrix.star_eq_conjTranspose] using norm_star X
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simp
  calc
    _ ≤ ‖(1 : Matrix n n ℂ)‖ + ‖Xᴴ * X‖ := norm_add_le _ _
    _ ≤ 1 + ‖Xᴴ‖ * ‖X‖ := add_le_add h1 (norm_mul_le _ _)
    _ ≤ (1 + ‖X‖) ^ 2 := by
      rw [hx]
      nlinarith only [norm_nonneg X]

/-- The literal diffusion square root in (6) has linear growth for every
Hermitian state. This estimate alone is not an SDE existence theorem. -/
theorem norm_paper_diffusionSqrt_le (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    ‖CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2))‖ ≤
      InverseAlgebra.noiseScale * (1 + ‖X‖) := by
  have hr : 0 ≤ InverseAlgebra.noiseScale := by
    dsimp only [InverseAlgebra.noiseScale]
    positivity
  have he : 1 + X ^ 2 = 1 + Xᴴ * X := by rw [hX.eq, pow_two]
  rw [he, half_gram_sqrt, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (norm_gramSqrt_le X) hr

end Continuity

end HermitianNormalization
end MatrixBougerol
