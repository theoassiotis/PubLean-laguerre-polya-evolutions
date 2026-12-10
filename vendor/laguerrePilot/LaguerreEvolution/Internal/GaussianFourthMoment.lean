module

public import LaguerreEvolution.Internal.BrownianSquareCompensation
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic

/-! Fourth Gaussian moments derived from the actual moment-generating function. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal ENNReal

namespace LaguerreGeneral.Internal

noncomputable def gaussianDerivativePolynomial (v : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => (gaussianDerivativePolynomial v n).derivative +
      C v * X * gaussianDerivativePolynomial v n

lemma gaussian_exp_hasDerivAt (v x : ℝ) :
    HasDerivAt (fun y => Real.exp (v * y ^ 2 / 2)) (v * x * Real.exp (v * x ^ 2 / 2)) x := by
  convert! ((((hasDerivAt_id x).pow 2).const_mul v).div_const 2).exp using 1
  all_goals simp only [Pi.pow_apply, id_eq]; ring

lemma polynomial_gaussian_exp_deriv (p : Polynomial ℝ) (v x : ℝ) :
    deriv (fun y => p.eval y * Real.exp (v * y ^ 2 / 2)) x =
      (p.derivative + C v * X * p).eval x * Real.exp (v * x ^ 2 / 2) := by
  have h := ((p.hasDerivAt x).mul (gaussian_exp_hasDerivAt v x)).deriv
  simp only [Pi.mul_def] at h
  rw [h]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

lemma gaussian_exp_iteratedDeriv (v : ℝ) (n : ℕ) :
    iteratedDeriv n (fun y => Real.exp (v * y ^ 2 / 2)) =
      fun x => (gaussianDerivativePolynomial v n).eval x * Real.exp (v * x ^ 2 / 2) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, gaussianDerivativePolynomial, eval_one, one_mul]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact polynomial_gaussian_exp_deriv _ v x

lemma gaussian_exp_fourth_deriv_zero (v : ℝ) :
    iteratedDeriv 4 (fun y => Real.exp (v * y ^ 2 / 2)) 0 = 3 * v ^ 2 := by
  rw [gaussian_exp_iteratedDeriv]
  norm_num [gaussianDerivativePolynomial, derivative_add, derivative_mul]
  ring

lemma integral_fourth_gaussianReal (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have hm := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v)
    (by simp only [integrableExpSet_id_gaussianReal, interior_univ, Set.mem_univ]) 4
  rw [mgf_id_gaussianReal] at hm
  simp only [zero_mul, zero_add] at hm
  exact hm.symm.trans (gaussian_exp_fourth_deriv_zero v)

set_option backward.isDefEq.respectTransparency false in
lemma brownian_increment_fourth_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    (∫ ω, (B t ω - B s ω) ^ 4 ∂P) = 3 * ((t : ℝ) - s) ^ 2 := by
  have h := (hB.hasLaw_sub t s).integral_comp
    ((measurable_id.pow_const 4).stronglyMeasurable.aestronglyMeasurable)
  simp only [id_eq, Function.comp_def, Pi.sub_apply] at h
  rw [integral_fourth_gaussianReal] at h
  simp only [coe_nndist, Real.dist_eq, sq_abs] at h
  convert! h using 1

lemma brownian_increment_square_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    MemLp (fun ω => (B t ω - B s ω) ^ 2) 2 P := by
  have h4 : MemLp (fun ω => B t ω - B s ω) 4 P :=
    ((hB.isGaussianProcess.hasGaussianLaw_eval t).memLp (by norm_num)).sub
      ((hB.isGaussianProcess.hasGaussianLaw_eval s).memLp (by norm_num))
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply le_antisymm
    · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_add, ENNReal.toReal_inv]
    · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_add, ENNReal.toReal_inv]⟩
  have hmul : MemLp ((fun ω => B t ω - B s ω) * (fun ω => B t ω - B s ω)) 2 P := h4.mul h4
  simpa only [Pi.mul_def, pow_two] using hmul

lemma brownian_centered_square_energy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ ω, ((B t ω - B s ω) ^ 2 - ((t : ℝ) - s)) ^ 2 ∂P) =
      2 * ((t : ℝ) - s) ^ 2 := by
  let d : ℝ := (t : ℝ) - s
  have hs := brownian_increment_square_memLp_two hB s t
  have h4 : Integrable (fun ω => (B t ω - B s ω) ^ 4) P := by
    convert! hs.integrable_sq using 1
    funext ω
    ring
  have h2 := (brownian_increment_memLp_two hB s t).integrable_sq
  have heq : (fun ω => ((B t ω - B s ω) ^ 2 - d) ^ 2) =
      (fun ω => (B t ω - B s ω) ^ 4 - (2 * d) * (B t ω - B s ω) ^ 2 + d ^ 2) := by
    funext ω
    ring
  change (∫ ω, ((B t ω - B s ω) ^ 2 - d) ^ 2 ∂P) = 2 * d ^ 2
  rw [heq]
  have hiadd := integral_add (h4.sub (h2.const_mul (2 * d))) (integrable_const (d ^ 2))
  simp only [Pi.sub_def] at hiadd
  rw [hiadd, integral_sub h4 (h2.const_mul (2 * d)), integral_const_mul, integral_const,
    brownian_increment_fourth_moment hB s t, brownian_increment_integral_sq hB s t hst]
  simp only [probReal_univ, one_smul]
  dsimp only [d]
  ring

end LaguerreGeneral.Internal
