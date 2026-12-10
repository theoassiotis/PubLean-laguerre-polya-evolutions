module

public import MatrixBougerol.HermitianNormalization
public import MatrixBougerol.VariationCoefficients

/-!
Literal tagged coefficients for the source Gamma noise. All results here
are finite deterministic coefficient identities, not stochastic covariance
or Brownian-characterization claims. True selects W and false selects B;
real matrix-coordinate rows use false for Re and true for Im.
-/

@[expose] public section

open Matrix
open scoped BigOperators Topology MatrixOrder ComplexOrder
open MatrixBougerol.HermitianNormalization

namespace MatrixBougerol.GammaCoefficients

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Explicit correspondence with the previously checked disjoint Sum drivers. -/
def tagEquiv : (Bool × (n × n × Bool)) ≃ ((n × n × Bool) ⊕ (n × n × Bool)) where
  toFun a := if a.1 then Sum.inl a.2 else Sum.inr a.2
  invFun a := a.elim (fun j => (true,j)) (fun j => (false,j))
  left_inv := by rintro ⟨b,j⟩; cases b <;> rfl
  right_inv := by intro a; cases a <;> rfl

/-- The literal normalized Gamma coefficient, with the original tagged drivers. -/
noncomputable def gammaCoefficient (X : Matrix n n ℂ) (a : Bool × (n × n × Bool)) : Matrix n n ℂ :=
  NoiseAlgebra.direction a.2 * (if a.1 then -X * gramInverseSqrt X else gramInverseSqrt X)

lemma gammaCoefficient_eq_gammaDirection (X : Matrix n n ℂ) (a : Bool × (n × n × Bool)) :
    gammaCoefficient X a = gammaDirection X (tagEquiv a) := by
  rcases a with ⟨b,j⟩
  cases b <;> rfl

lemma gamma_bilinear_tagged (X : Matrix n n ℂ) (i j k l : n) :
    ∑ a, gammaCoefficient X a i j * gammaCoefficient X a k l = 0 := by
  simpa only [gammaCoefficient_eq_gammaDirection] using
    ((tagEquiv (n := n)).sum_comp (fun a => gammaDirection X a i j * gammaDirection X a k l)).trans
      (gamma_bilinear X i j k l)

lemma gamma_sesquilinear_tagged (X : Matrix n n ℂ) (i j k l : n) :
    ∑ a, gammaCoefficient X a i j * star (gammaCoefficient X a k l) =
      if i = k ∧ j = l then 2 else 0 := by
  simpa only [gammaCoefficient_eq_gammaDirection] using
    ((tagEquiv (n := n)).sum_comp (fun a => gammaDirection X a i j * star (gammaDirection X a k l))).trans
      (gamma_sesquilinear X i j k l)

/-- Literal real rows of the complex coefficient matrix. -/
noncomputable def gammaRealCoefficient (X : Matrix n n ℂ) (u : n × n × Bool)
    (a : Bool × (n × n × Bool)) : ℝ :=
  if u.2.2 then (gammaCoefficient X a u.1 u.2.1).im else (gammaCoefficient X a u.1 u.2.1).re

/-- All four real/imaginary contractions, with unit variance for each real coordinate. -/
lemma real_imag_contractions (X : Matrix n n ℂ) (i j k l : n) :
    (∑ a, (gammaCoefficient X a i j).re * (gammaCoefficient X a k l).re = if i = k ∧ j = l then 1 else 0) ∧
    (∑ a, (gammaCoefficient X a i j).im * (gammaCoefficient X a k l).im = if i = k ∧ j = l then 1 else 0) ∧
    (∑ a, (gammaCoefficient X a i j).re * (gammaCoefficient X a k l).im = 0) ∧
    (∑ a, (gammaCoefficient X a i j).im * (gammaCoefficient X a k l).re = 0) := by
  have hbR := congrArg Complex.re (gamma_bilinear_tagged X i j k l)
  have hbI := congrArg Complex.im (gamma_bilinear_tagged X i j k l)
  have hsR := congrArg Complex.re (gamma_sesquilinear_tagged X i j k l)
  have hsI := congrArg Complex.im (gamma_sesquilinear_tagged X i j k l)
  simp only [Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib, Complex.zero_re] at hbR
  simp only [Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib, Complex.zero_im] at hbI
  simp only [Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add, Finset.sum_add_distrib] at hsR
  simp only [Complex.im_sum, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsI
  by_cases h : i = k ∧ j = l
  · simp [h] at hbR hbI hsR hsI ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp [h] at hbR hbI hsR hsI ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The literal real coefficient rows are orthonormal, for every complex state X. -/
lemma gammaReal_rowGram (X : Matrix n n ℂ) (u v : n × n × Bool) :
    ∑ a, gammaRealCoefficient X u a * gammaRealCoefficient X v a = if u = v then 1 else 0 := by
  rcases u with ⟨i,j,r⟩
  rcases v with ⟨k,l,s⟩
  obtain ⟨hRR,hII,hRI,hIR⟩ := real_imag_contractions X i j k l
  cases r <;> cases s
  · simpa [gammaRealCoefficient] using hRR
  · simpa [gammaRealCoefficient] using hRI
  · simpa [gammaRealCoefficient] using hIR
  · simpa [gammaRealCoefficient] using hII

lemma abs_gammaRealCoefficient_le_one (X : Matrix n n ℂ) (u : n × n × Bool)
    (a : Bool × (n × n × Bool)) : |gammaRealCoefficient X u a| ≤ 1 := by
  have hd : ∑ b, (gammaRealCoefficient X u b) ^ 2 = 1 := by
    simpa only [pow_two, ite_true] using gammaReal_rowGram X u u
  have hs : (gammaRealCoefficient X u a) ^ 2 ≤ ∑ b, (gammaRealCoefficient X u b) ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (gammaRealCoefficient X u b)) (Finset.mem_univ a)
  rw [hd] at hs
  rw [abs_le]
  constructor <;> nlinarith

lemma norm_gammaRealCoefficient_le_one (X : Matrix n n ℂ) (u : n × n × Bool)
    (a : Bool × (n × n × Bool)) : ‖gammaRealCoefficient X u a‖ ≤ 1 :=
  abs_gammaRealCoefficient_le_one X u a

lemma continuous_gammaCoefficient (a : Bool × (n × n × Bool)) :
    Continuous (fun X : Matrix n n ℂ => gammaCoefficient X a) := by
  simp_rw [gammaCoefficient_eq_gammaDirection]
  exact continuous_gammaDirection (tagEquiv a)

lemma continuous_gammaRealCoefficient (u : n × n × Bool) (a : Bool × (n × n × Bool)) :
    Continuous (fun X : Matrix n n ℂ => gammaRealCoefficient X u a) := by
  have hc := (continuous_apply u.2.1).comp ((continuous_apply u.1).comp (continuous_gammaCoefficient a))
  cases h : u.2.2
  · simp only [gammaRealCoefficient, h, Bool.false_eq_true, ite_false]
    convert Complex.continuous_re.comp hc using 1
    funext X
    rfl
  · simp only [gammaRealCoefficient, h, ite_true]
    convert Complex.continuous_im.comp hc using 1
    funext X
    rfl

/-- The tagged symmetrized Gamma noise recovers the literal source coefficient. -/
lemma gamma_symmetrized_reconstruction_tagged (X : Matrix n n ℂ) (hX : X.IsHermitian)
    (a : Bool × (n × n × Bool)) :
    gammaCoefficient X a * CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) +
      CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) * (gammaCoefficient X a)ᴴ =
      VariationCoefficients.sourceDiffusion X a := by
  rw [gammaCoefficient_eq_gammaDirection]
  rw [gamma_symmetrized_reconstruction X hX (tagEquiv a)]
  rcases a with ⟨b,j⟩
  cases b
  · exact (VariationCoefficients.hermitianDirection_eq_noiseScale j).symm
  · simp only [tagEquiv, Equiv.coe_fn_mk, ite_true, Sum.elim_inl,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hX.eq,
      VariationCoefficients.sourceDiffusion, neg_smul, smul_add]
    module

end MatrixBougerol.GammaCoefficients
