module

public import MatrixBougerol.HuaPickrellGeneratorBalance

/-! The proposed covariance operator is identified with the ACTUAL source
matrix noise under the real Hilbert–Schmidt pairing. Density differentiation
and semigroup invariance are not asserted. -/

@[expose] public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace MatrixBougerol.HuaPickrellGeneratorBalance

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def symmetrizedNoiseHSGram (R H : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a : n × n × Bool,
    (Matrix.trace ((NoiseAlgebra.direction a*R+R*(NoiseAlgebra.direction a)ᴴ)*H)).re •
      (NoiseAlgebra.direction a*R+R*(NoiseAlgebra.direction a)ᴴ)

lemma symmetrizedNoiseHSGram_eq (R H : Matrix n n ℂ) (hR : R.IsHermitian) (hH : H.IsHermitian) :
    symmetrizedNoiseHSGram R H = (2 : ℝ) • (R*R*H+H*(R*R)) := by
  let z := fun a : n × n × Bool => (Matrix.trace ((NoiseAlgebra.direction a)ᴴ*H*R)).re
  have hz (a : n × n × Bool) : Matrix.trace (NoiseAlgebra.direction a*R*H) =
      star (Matrix.trace ((NoiseAlgebra.direction a)ᴴ*H*R)) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hR.eq, hH.eq]
    simpa only [Matrix.mul_assoc] using (Matrix.trace_mul_cycle R H (NoiseAlgebra.direction a)).symm
  have hc (a : n × n × Bool) :
      (Matrix.trace ((NoiseAlgebra.direction a*R+R*(NoiseAlgebra.direction a)ᴴ)*H)).re = 2*z a := by
    have ht : Matrix.trace (R*(NoiseAlgebra.direction a)ᴴ*H) =
        Matrix.trace ((NoiseAlgebra.direction a)ᴴ*H*R) := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm R ((NoiseAlgebra.direction a)ᴴ*H)
    simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re, hz, ht, Complex.star_def, Complex.conj_re, z]
    ring
  have hp : (∑ a : n × n × Bool, z a • NoiseAlgebra.direction a) = H*R := by
    simpa only [Matrix.mul_assoc, z] using matrixUnit_real_parseval (H*R)
  have hpc : (∑ a : n × n × Bool, z a • (NoiseAlgebra.direction a)ᴴ) = R*H := by
    have h := congrArg Matrix.conjTranspose hp
    simpa only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_mul, hR.eq, hH.eq] using h
  have he (a : n × n × Bool) : (2*z a) • (NoiseAlgebra.direction a*R+R*(NoiseAlgebra.direction a)ᴴ) =
      (2 : ℝ) • ((z a • NoiseAlgebra.direction a)*R+R*(z a • (NoiseAlgebra.direction a)ᴴ)) := by
    simp only [smul_add, smul_smul, Matrix.smul_mul, Matrix.mul_smul]
  simp only [symmetrizedNoiseHSGram, hc, he, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← Matrix.sum_mul, ← Matrix.mul_sum, hp, hpc]
  congr 1
  noncomm_ring

lemma gramDiffusionRoot_square (X : Matrix n n ℂ) :
    SDECoefficients.gramDiffusionRoot X * SDECoefficients.gramDiffusionRoot X =
      (1/2 : ℝ) • (1+Xᴴ*X) := by
  have hc : InverseAlgebra.noiseScale * InverseAlgebra.noiseScale = (1/2 : ℝ) := by
    nlinarith only [InverseAlgebra.twice_noiseScale_sq]
  simp only [SDECoefficients.gramDiffusionRoot, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [CFC.sqrt_mul_sqrt_self _ (HermitianNormalization.gram_posDef X).posSemidef.nonneg, hc]

/-- Actual source covariance in the real HS pairing <H,K>=Re Tr(HK).
At zero this is 2 Id, with the paper's variance-dt real/imaginary drivers. -/
theorem source_noise_HS_covariance (X H : Matrix n n ℂ) (hX : X.IsHermitian) (hH : H.IsHermitian) :
    (∑ a : n × n × Bool,
      (Matrix.trace (SDECoefficients.diffusionDirection (NoiseAlgebra.direction a) X * H)).re •
        SDECoefficients.diffusionDirection (NoiseAlgebra.direction a) X) = covarianceOperator X H := by
  have hR : (SDECoefficients.gramDiffusionRoot X).IsHermitian := by
    rw [SDECoefficients.gramDiffusionRoot, ← HermitianNormalization.half_gram_sqrt]
    exact (CFC.sqrt_nonneg _).posSemidef.isHermitian
  change symmetrizedNoiseHSGram (SDECoefficients.gramDiffusionRoot X) H = _
  rw [symmetrizedNoiseHSGram_eq _ _ hR hH, gramDiffusionRoot_square, hX.eq, ← pow_two]
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul]
  norm_num [covarianceOperator]

end MatrixBougerol.HuaPickrellGeneratorBalance
