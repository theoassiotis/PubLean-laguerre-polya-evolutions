module

public import MatrixBougerol.HermitianForcingIntegral

/-!
# Deterministic coefficient algebra for Proposition 2.3

These are literal matrix expressions consumed by two actual matrix Itô
products. This file proves no stochastic identity. True selects W noise;
false selects the independent forcing B noise. No Hermitian hypothesis is
needed for the coefficient contractions.
-/

@[expose] public section

open Matrix
open scoped BigOperators
open MatrixBougerol.InverseAlgebra
open MatrixBougerol.HermitianForcingIntegral

namespace MatrixBougerol.VariationCoefficients

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- K=M⁻¹: W acts on its left; forcing B does not enter K. -/
noncomputable def inverseCoefficient (K : Matrix n n ℂ) (q : Bool × (n × n × Bool)) : Matrix n n ℂ :=
  if q.1 then (-noiseScale) • (NoiseAlgebra.direction q.2 * K) else 0

/-- The forcing is M H_j M† and is driven only by B. -/
noncomputable def forcingCoefficient (M : Matrix n n ℂ) (q : Bool × (n × n × Bool)) : Matrix n n ℂ :=
  if q.1 then 0 else forcingDiffusion M q.2

/-- K†: the adjoint W direction acts on its right. -/
noncomputable def inverseAdjointCoefficient (K : Matrix n n ℂ) (q : Bool × (n × n × Bool)) : Matrix n n ℂ :=
  if q.1 then (-noiseScale) • (Kᴴ * (NoiseAlgebra.direction q.2)ᴴ) else 0

noncomputable def firstProductDiffusion (K M A : Matrix n n ℂ) (q : Bool × (n × n × Bool)) : Matrix n n ℂ :=
  K * forcingCoefficient M q + inverseCoefficient K q * A

noncomputable def firstProductDrift (ν μ : ℝ) (K M A : Matrix n n ℂ) : Matrix n n ℂ :=
  K * forcingDrift μ M + ((-ν) • K) * A +
    ∑ q : Bool × (n × n × Bool), inverseCoefficient K q * forcingCoefficient M q

noncomputable def secondProductDiffusion (K M A : Matrix n n ℂ) (q : Bool × (n × n × Bool)) : Matrix n n ℂ :=
  (K * A) * inverseAdjointCoefficient K q + firstProductDiffusion K M A q * Kᴴ

noncomputable def secondProductDrift (ν μ : ℝ) (K M A : Matrix n n ℂ) : Matrix n n ℂ :=
  (K * A) * ((-ν) • Kᴴ) + firstProductDrift ν μ K M A * Kᴴ +
    ∑ q : Bool × (n × n × Bool), firstProductDiffusion K M A q * inverseAdjointCoefficient K q

/-- Proposition 2.3's literal unsquared-root noise, for the joint W/B driver. -/
noncomputable def sourceDiffusion (X : Matrix n n ℂ) (q : Bool × (n × n × Bool)) : Matrix n n ℂ :=
  if q.1 then (-noiseScale) • (NoiseAlgebra.direction q.2 * X + X * (NoiseAlgebra.direction q.2)ᴴ)
  else hermitianDirection q.2

omit [Fintype n] in
lemma hermitianDirection_eq_noiseScale (j : n × n × Bool) :
    hermitianDirection j = noiseScale • (NoiseAlgebra.direction j + (NoiseAlgebra.direction j)ᴴ) := by
  simp only [hermitianDirection, noiseScale, one_div]

lemma mixed_first_contraction_zero (K M : Matrix n n ℂ) :
    ∑ q : Bool × (n × n × Bool), inverseCoefficient K q * forcingCoefficient M q = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨b,j⟩ _
  cases b <;> simp [inverseCoefficient, forcingCoefficient]

lemma firstProductDiffusion_W (K M A : Matrix n n ℂ) (j : n × n × Bool) :
    firstProductDiffusion K M A (true,j) = (-noiseScale) • (NoiseAlgebra.direction j * (K * A)) := by
  simp [firstProductDiffusion, inverseCoefficient, forcingCoefficient, Matrix.mul_assoc]

lemma firstProductDiffusion_B (K M A : Matrix n n ℂ) (j : n × n × Bool) :
    firstProductDiffusion K M A (false,j) = K * forcingDiffusion M j := by
  simp [firstProductDiffusion, inverseCoefficient, forcingCoefficient]

lemma firstProductDrift_eq (ν μ : ℝ) (K M A : Matrix n n ℂ) :
    firstProductDrift ν μ K M A = K * forcingDrift μ M + (-ν) • (K * A) := by
  rw [firstProductDrift, mixed_first_contraction_zero, add_zero]
  simp

lemma secondProductDiffusion_W (K M A : Matrix n n ℂ) (j : n × n × Bool) :
    secondProductDiffusion K M A (true,j) =
      (-noiseScale) • (NoiseAlgebra.direction j * (K * A * Kᴴ) +
        (K * A * Kᴴ) * (NoiseAlgebra.direction j)ᴴ) := by
  rw [secondProductDiffusion, firstProductDiffusion_W]
  simp [inverseAdjointCoefficient, Matrix.mul_assoc, smul_add, add_comm]

lemma conjTranspose_inverse_product (K M : Matrix n n ℂ) (hKM : K * M = 1) : Mᴴ * Kᴴ = 1 := by
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose hKM

lemma secondProductDiffusion_B (K M A : Matrix n n ℂ) (hKM : K * M = 1) (j : n × n × Bool) :
    secondProductDiffusion K M A (false,j) = hermitianDirection j := by
  rw [secondProductDiffusion, firstProductDiffusion_B]
  simp only [inverseAdjointCoefficient, Bool.false_eq_true, ↓reduceIte, Matrix.mul_zero, zero_add,
    forcingDiffusion]
  simp only [← Matrix.mul_assoc]
  rw [hKM, Matrix.one_mul, Matrix.mul_assoc, conjTranspose_inverse_product K M hKM, Matrix.mul_one]

lemma secondProductDiffusion_eq_source (K M A : Matrix n n ℂ) (hKM : K * M = 1)
    (q : Bool × (n × n × Bool)) :
    secondProductDiffusion K M A q = sourceDiffusion (K * A * Kᴴ) q := by
  rcases q with ⟨b,j⟩
  cases b
  · exact secondProductDiffusion_B K M A hKM j
  · exact secondProductDiffusion_W K M A j

/-- The only surviving second-product contraction is exactly Tr(X) I. -/
lemma secondProduct_quadratic_trace (K M A : Matrix n n ℂ) :
    ∑ q : Bool × (n × n × Bool), firstProductDiffusion K M A q * inverseAdjointCoefficient K q =
      Matrix.trace (K * A * Kᴴ) • (1 : Matrix n n ℂ) := by
  have hp j : firstProductDiffusion K M A (true,j) * inverseAdjointCoefficient K (true,j) =
      (noiseScale • NoiseAlgebra.direction j) * (K * A * Kᴴ) *
        (noiseScale • NoiseAlgebra.direction j)ᴴ := by
    rw [firstProductDiffusion_W]
    simp [inverseAdjointCoefficient, Matrix.conjTranspose_smul, Matrix.mul_assoc,
      smul_smul]
  calc
    _ = ∑ j : n × n × Bool, firstProductDiffusion K M A (true,j) * inverseAdjointCoefficient K (true,j) := by
      simp [Fintype.sum_prod_type, inverseAdjointCoefficient]
    _ = _ := by
      simp_rw [hp]
      exact normalized_adjoint_contraction (K * A * Kᴴ)

lemma forcingDrift_conjugated (μ : ℝ) (K M : Matrix n n ℂ) (hKM : K * M = 1) :
    K * forcingDrift μ M * Kᴴ = (Real.sqrt 2 * μ) • (1 : Matrix n n ℂ) := by
  simp only [forcingDrift, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc K M, hKM, Matrix.one_mul, conjTranspose_inverse_product K M hKM]

/-- Literal drift in the paper before its Brownian square-root change. -/
lemma secondProductDrift_eq_source (ν μ : ℝ) (K M A : Matrix n n ℂ) (hKM : K * M = 1) :
    secondProductDrift ν μ K M A =
      (-2 * ν) • (K * A * Kᴴ) + (Real.sqrt 2 * μ) • (1 : Matrix n n ℂ) +
        Matrix.trace (K * A * Kᴴ) • (1 : Matrix n n ℂ) := by
  rw [secondProductDrift, firstProductDrift_eq, secondProduct_quadratic_trace]
  simp only [Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [forcingDrift_conjugated μ K M hKM]
  module

end MatrixBougerol.VariationCoefficients
