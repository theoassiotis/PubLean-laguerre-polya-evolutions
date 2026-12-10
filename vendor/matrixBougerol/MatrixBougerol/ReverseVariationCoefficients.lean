module

public import MatrixBougerol.VariationRegularity
import Mathlib.Tactic

/-! # Reverse variation-of-constants coefficient contractions

These are exact matrix coefficient identities, not stochastic-process laws.
-/

@[expose] public section

open Matrix
open scoped BigOperators
open MatrixBougerol.InverseAlgebra MatrixBougerol.VariationCoefficients
open MatrixBougerol.VariationRegularity MatrixBougerol.HermitianForcingIntegral

namespace MatrixBougerol.ReverseVariationCoefficients

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def forwardCoefficient (M : Matrix n n ℂ) (q : Bool × (n × n × Bool)) : Matrix n n ℂ :=
  if q.1 then noiseScale • (M * NoiseAlgebra.direction q.2) else 0

noncomputable def forwardAdjointCoefficient (M : Matrix n n ℂ) (q : Bool × (n × n × Bool)) : Matrix n n ℂ :=
  if q.1 then noiseScale • ((NoiseAlgebra.direction q.2)ᴴ * Mᴴ) else 0

lemma forwardCoefficient_adjoint (M : Matrix n n ℂ) (q : Bool × (n × n × Bool)) :
    (forwardCoefficient M q)ᴴ = forwardAdjointCoefficient M q := by
  rcases q with ⟨b,a⟩
  cases b <;> simp [forwardCoefficient, forwardAdjointCoefficient, Matrix.conjTranspose_smul]

noncomputable def firstDiffusion (M X : Matrix n n ℂ) (q : Bool × (n × n × Bool)) : Matrix n n ℂ :=
  M * sourceDiffusion X q + forwardCoefficient M q * X

lemma firstDiffusion_W (M X : Matrix n n ℂ) (a : n × n × Bool) :
    firstDiffusion M X (true,a) = (-noiseScale) • ((M * X) * (NoiseAlgebra.direction a)ᴴ) := by
  simp only [firstDiffusion, sourceDiffusion, forwardCoefficient, ite_true,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, smul_add, Matrix.mul_assoc]
  module

lemma firstDiffusion_B (M X : Matrix n n ℂ) (a : n × n × Bool) :
    firstDiffusion M X (false,a) = M * hermitianDirection a := by
  simp [firstDiffusion, sourceDiffusion, forwardCoefficient]

lemma first_noConjugate_quadratic (M X : Matrix n n ℂ) :
    ∑ a : n × n × Bool, (noiseScale • (M * NoiseAlgebra.direction a)) *
      ((-noiseScale) • (NoiseAlgebra.direction a * X)) = 0 := by
  have he (a : n × n × Bool) :
      (noiseScale • (M * NoiseAlgebra.direction a)) * ((-noiseScale) • (NoiseAlgebra.direction a * X)) =
      (noiseScale * -noiseScale) • (M * (NoiseAlgebra.direction a * (1 : Matrix n n ℂ) * NoiseAlgebra.direction a) * X) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.mul_assoc, mul_neg, neg_mul]
  simp_rw [he]
  rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
    NoiseAlgebra.sum_direction_mul_mul, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

lemma first_adjoint_quadratic (M X : Matrix n n ℂ) :
    ∑ a : n × n × Bool, (noiseScale • (M * NoiseAlgebra.direction a)) *
      ((-noiseScale) • (X * (NoiseAlgebra.direction a)ᴴ)) = -(Matrix.trace X) • M := by
  have he (a : n × n × Bool) :
      (noiseScale • (M * NoiseAlgebra.direction a)) * ((-noiseScale) • (X * (NoiseAlgebra.direction a)ᴴ)) =
      -(M * ((noiseScale • NoiseAlgebra.direction a) * X * (noiseScale • NoiseAlgebra.direction a)ᴴ)) := by
    simp [Matrix.conjTranspose_smul, smul_smul, Matrix.mul_assoc]
  simp_rw [he]
  rw [Finset.sum_neg_distrib, ← Matrix.mul_sum, normalized_adjoint_contraction]
  simp

lemma first_quadratic_trace (M X : Matrix n n ℂ) :
    ∑ q : Bool × (n × n × Bool), forwardCoefficient M q * sourceDiffusion X q =
      -(Matrix.trace X) • M := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, forwardCoefficient, sourceDiffusion, Bool.false_eq_true,
    ↓reduceIte, Matrix.zero_mul, Finset.sum_const_zero, add_zero]
  simp only [smul_add, Matrix.mul_add, Finset.sum_add_distrib]
  rw [first_noConjugate_quadratic, first_adjoint_quadratic, zero_add]

noncomputable def firstDrift (ν μ : ℝ) (M X : Matrix n n ℂ) : Matrix n n ℂ :=
  M * sourceDrift ν μ X + (ν • M) * X +
    ∑ q : Bool × (n × n × Bool), forwardCoefficient M q * sourceDiffusion X q

lemma firstDrift_eq (ν μ : ℝ) (M X : Matrix n n ℂ) (hX : X.IsHermitian) :
    firstDrift ν μ M X = (-ν) • (M * X) + (Real.sqrt 2 * μ) • M := by
  rw [firstDrift, sourceDrift_eq_complex_trace ν μ X hX, first_quadratic_trace]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, neg_smul]
  module

noncomputable def secondDiffusion (M X : Matrix n n ℂ) (q : Bool × (n × n × Bool)) : Matrix n n ℂ :=
  (M * X) * forwardAdjointCoefficient M q + firstDiffusion M X q * Mᴴ

lemma secondDiffusion_eq_forcing (M X : Matrix n n ℂ) (q : Bool × (n × n × Bool)) :
    secondDiffusion M X q = forcingCoefficient M q := by
  rcases q with ⟨b,a⟩
  cases b
  · simp [secondDiffusion, forwardAdjointCoefficient, firstDiffusion_B, forcingCoefficient, forcingDiffusion]
  · rw [secondDiffusion, firstDiffusion_W]
    simp [forwardAdjointCoefficient, forcingCoefficient, Matrix.mul_assoc]

lemma adjoint_direction_square_sum :
    ∑ a : n × n × Bool, (NoiseAlgebra.direction a)ᴴ * (NoiseAlgebra.direction a)ᴴ = 0 := by
  have h := congrArg Matrix.conjTranspose (NoiseAlgebra.sum_direction_mul_mul (1 : Matrix n n ℂ))
  simpa only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero, Matrix.one_mul, Matrix.mul_one] using h

lemma second_quadratic_zero (M X : Matrix n n ℂ) :
    ∑ q : Bool × (n × n × Bool), firstDiffusion M X q * forwardAdjointCoefficient M q = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, forwardAdjointCoefficient,
    Bool.false_eq_true, ↓reduceIte, Matrix.mul_zero, Finset.sum_const_zero, add_zero, firstDiffusion_W]
  have he (a : n × n × Bool) :
      ((-noiseScale) • ((M * X) * (NoiseAlgebra.direction a)ᴴ)) *
        (noiseScale • ((NoiseAlgebra.direction a)ᴴ * Mᴴ)) =
      ((-noiseScale) * noiseScale) • ((M * X) * ((NoiseAlgebra.direction a)ᴴ * (NoiseAlgebra.direction a)ᴴ) * Mᴴ) := by
    simp [smul_smul, Matrix.mul_assoc]
  simp_rw [he]
  rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
    adjoint_direction_square_sum, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

noncomputable def secondDrift (ν μ : ℝ) (M X : Matrix n n ℂ) : Matrix n n ℂ :=
  (M * X) * (ν • Mᴴ) + firstDrift ν μ M X * Mᴴ +
    ∑ q : Bool × (n × n × Bool), firstDiffusion M X q * forwardAdjointCoefficient M q

lemma secondDrift_eq_forcing (ν μ : ℝ) (M X : Matrix n n ℂ) (hX : X.IsHermitian) :
    secondDrift ν μ M X = forcingDrift μ M := by
  rw [secondDrift, firstDrift_eq ν μ M X hX, second_quadratic_zero, add_zero]
  simp only [Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, forcingDrift]
  module

lemma continuous_forwardCoefficient (q : Bool × (n × n × Bool)) :
    Continuous (fun M : Matrix n n ℂ => forwardCoefficient M q) := by
  rcases q with ⟨b,a⟩
  cases b <;> simp only [forwardCoefficient, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

lemma continuous_forwardAdjointCoefficient (q : Bool × (n × n × Bool)) :
    Continuous (fun M : Matrix n n ℂ => forwardAdjointCoefficient M q) := by
  rcases q with ⟨b,a⟩
  cases b <;> simp only [forwardAdjointCoefficient, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

lemma continuous_firstDiffusion (q : Bool × (n × n × Bool)) :
    Continuous (fun p : Matrix n n ℂ × Matrix n n ℂ => firstDiffusion p.1 p.2 q) := by
  unfold firstDiffusion
  exact (continuous_fst.mul ((continuous_sourceDiffusion q).comp continuous_snd)).add
    (((continuous_forwardCoefficient q).comp continuous_fst).mul continuous_snd)

lemma continuous_firstDrift (ν μ : ℝ) :
    Continuous (fun p : Matrix n n ℂ × Matrix n n ℂ => firstDrift ν μ p.1 p.2) := by
  unfold firstDrift
  exact ((continuous_fst.mul ((continuous_sourceDrift ν μ).comp continuous_snd)).add
    ((continuous_fst.const_smul ν).mul continuous_snd)).add
    (continuous_finsetSum _ fun q _ =>
      ((continuous_forwardCoefficient q).comp continuous_fst).mul
        ((continuous_sourceDiffusion q).comp continuous_snd))

end MatrixBougerol.ReverseVariationCoefficients
