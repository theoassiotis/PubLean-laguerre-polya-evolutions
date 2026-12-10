module

public import MatrixBougerol.HermitianResolventScore
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! Uniform operator-norm bounds for the actual Hua–Pickrell density score.
The estimates do not require moments of the Hua–Pickrell probability. -/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MatrixBougerol.HuaPickrellScoreBound

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma cfc_gramInverse (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    cfc (fun x : ℝ => (1+x^2)⁻¹) X = (1+X^2)⁻¹ := by
  have hp : cfc (fun x : ℝ => 1+x^2) X = 1+X^2 := by
    rw [cfc_add X (fun _ : ℝ => 1) (fun x : ℝ => x^2), cfc_const_one ℝ X, cfc_pow_id (R := ℝ) X 2]
  have hm : (1+X^2)*cfc (fun x : ℝ => (1+x^2)⁻¹) X = 1 := by
    have hc1 : Continuous (fun x : ℝ => 1+x^2) := by fun_prop
    have hc2 : Continuous (fun x : ℝ => (1+x^2)⁻¹) := hc1.inv₀ (fun x => by positivity)
    rw [← hp, ← cfc_mul (fun x : ℝ => 1+x^2) (fun x : ℝ => (1+x^2)⁻¹) X
      hc1.continuousOn hc2.continuousOn]
    have he : (fun x : ℝ => (1+x^2)*(1+x^2)⁻¹) = fun _ => 1 := by
      funext x
      exact mul_inv_cancel₀ (by positivity)
    rw [he, cfc_const_one ℝ X]
  exact (Matrix.inv_eq_right_inv hm).symm

lemma norm_gramInverse_le_one (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    ‖(1+X^2)⁻¹‖ ≤ 1 := by
  rw [← cfc_gramInverse X hX]
  apply norm_cfc_le (by norm_num)
  intro x _
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith only [sq_nonneg x])

lemma norm_self_mul_gramInverse_le_one (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    ‖X*(1+X^2)⁻¹‖ ≤ 1 := by
  have hc : Continuous (fun x : ℝ => (1+x^2)⁻¹) :=
    (show Continuous (fun x : ℝ => 1+x^2) by fun_prop).inv₀ (fun x => by positivity)
  have he : X*(1+X^2)⁻¹ = cfc (fun x : ℝ => x*(1+x^2)⁻¹) X := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => (1+x^2)⁻¹) X continuous_id.continuousOn hc.continuousOn,
      cfc_gramInverse X hX]
    exact congrArg (fun A : Matrix n n ℂ => A*(1+X^2)⁻¹) (cfc_id ℝ X).symm
  rw [he]
  apply norm_cfc_le (by norm_num)
  intro x _
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (show 0 < 1+x^2 by positivity)]
  have h : |x| ≤ 1+x^2 := by
    nlinarith only [sq_nonneg (|x|-1), sq_abs x, sq_nonneg x]
  exact (mul_inv_le_iff₀ (show 0 < 1+x^2 by positivity)).mpr (by simpa only [one_mul] using h)

/-- A uniform bound on the literal score matrix, for every Hermitian X. -/
theorem norm_densityScoreCandidate_le (s : ℂ) (X : Matrix n n ℂ)
    (hX : X.IsHermitian) :
    ‖HuaPickrellGeneratorBalance.densityScoreCandidate s X‖ ≤
      |-2*(s.re+(Fintype.card n : ℝ))| + |2*s.im| := by
  unfold HuaPickrellGeneratorBalance.densityScoreCandidate
  calc
    _ ≤ ‖(-2*(s.re+(Fintype.card n : ℝ))) • (X*(1+X^2)⁻¹)‖ +
        ‖(2*s.im) • (1+X^2)⁻¹‖ := norm_add_le _ _
    _ = |-2*(s.re+(Fintype.card n : ℝ))| * ‖X*(1+X^2)⁻¹‖ +
        |2*s.im| * ‖(1+X^2)⁻¹‖ := by rw [norm_smul, norm_smul]; rfl
    _ ≤ _ := by
      have h1 := norm_self_mul_gramInverse_le_one X hX
      have h2 := norm_gramInverse_le_one X hX
      nlinarith only [mul_le_mul_of_nonneg_left h1 (abs_nonneg (-2*(s.re+(Fintype.card n : ℝ)))),
        mul_le_mul_of_nonneg_left h2 (abs_nonneg (2*s.im))]

end MatrixBougerol.HuaPickrellScoreBound
