import CauchyMoments.MomentHahnIdentification
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.Polynomial

/-! The real Jacobi polynomials in Golinskii (5) and (6), with the
`(1 - x)^α (1 + x)^β` weight. We use the terminating hypergeometric
expansion in the variable `(1 - x) / 2`, retaining Szegő's endpoint
normalization before division by the weighted norm. -/

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

namespace ISDE

/-- The value of the classical Jacobi polynomial at `1`. -/
def jacobiEndpointFactor (α : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (α + 1) / (n.factorial : ℝ)

/-- Coefficient of `((1 - x) / 2)^k` after removing the endpoint factor. -/
def jacobiFiniteCoefficient (α β : ℝ) (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (n.descFactorial k : ℝ) * (ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) /
    ((ascPochhammer ℝ k).eval (α + 1) * (k.factorial : ℝ))

private def jacobiShiftedSeries (α β : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (jacobiFiniteCoefficient α β n k) * X ^ k

private def jacobiChangeOfVariable : ℝ[X] := C (1 / 2 : ℝ) * (1 - X)

/-- The classical Jacobi polynomial, in the usual value-at-one convention. -/
def classicalJacobi (α β : ℝ) (n : ℕ) : ℝ[X] :=
  C (jacobiEndpointFactor α n) * (jacobiShiftedSeries α β n).comp jacobiChangeOfVariable

theorem classicalJacobi_eval (α β : ℝ) (n : ℕ) (x : ℝ) :
    (classicalJacobi α β n).eval x = jacobiEndpointFactor α n *
      ∑ k ∈ Finset.range (n + 1), jacobiFiniteCoefficient α β n k * ((1 - x) / 2) ^ k := by
  have hL : jacobiChangeOfVariable.eval x = (1 - x) / 2 := by
    simp only [jacobiChangeOfVariable, eval_mul, eval_sub, eval_C, eval_one, eval_X]
    ring
  simp only [classicalJacobi, eval_mul, eval_C, eval_comp, hL, jacobiShiftedSeries,
    eval_finsetSum, eval_pow, eval_X]

theorem ascPochhammer_eval_neg_rank (n k : ℕ) (hk : k ≤ n) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) = (-1 : ℝ) ^ k * (n.descFactorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih (by omega), pow_succ, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega : k ≤ n)]
    ring

/-- The terminating hypergeometric series with ordinary rising Pochhammer
factors, as used directly in the endpoint estimate. -/
theorem classicalJacobi_eval_ascPochhammer (α β : ℝ) (n : ℕ) (x : ℝ) :
    (classicalJacobi α β n).eval x = jacobiEndpointFactor α n *
      ∑ k ∈ Finset.range (n + 1),
        (ascPochhammer ℝ k).eval (-(n : ℝ)) *
          (ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) * ((1 - x) / 2) ^ k /
          ((ascPochhammer ℝ k).eval (α + 1) * (k.factorial : ℝ)) := by
  rw [classicalJacobi_eval]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [ascPochhammer_eval_neg_rank n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  simp only [jacobiFiniteCoefficient, div_eq_mul_inv]
  ring

@[simp] theorem jacobiFiniteCoefficient_zero (α β : ℝ) (n : ℕ) :
    jacobiFiniteCoefficient α β n 0 = 1 := by
  simp [jacobiFiniteCoefficient]

@[simp] private theorem jacobiShiftedSeries_coeff (α β : ℝ) (n k : ℕ) :
    (jacobiShiftedSeries α β n).coeff k = if k ≤ n then jacobiFiniteCoefficient α β n k else 0 := by
  rw [jacobiShiftedSeries, finsetSum_coeff]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
    · simp only [coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro j _ hj
      simp [coeff_C_mul, coeff_X_pow, hj.symm]
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [coeff_C_mul, coeff_X_pow, hjk]

theorem jacobiEndpointFactor_pos (α : ℝ) (n : ℕ) (hα : -1 < α) : 0 < jacobiEndpointFactor α n :=
  div_pos (ascPochhammer_pos _ _ (by linarith)) (by exact_mod_cast Nat.factorial_pos n)

theorem jacobiEndpointFactor_eq_gamma (α : ℝ) (n : ℕ) (hα : -1 < α) :
    jacobiEndpointFactor α n = Real.Gamma ((n : ℝ) + α + 1) /
      (Real.Gamma (α + 1) * Real.Gamma ((n : ℝ) + 1)) := by
  rw [show (n : ℝ) + α + 1 = α + 1 + (n : ℝ) by ring,
    CauchyMoments.Real_Gamma_add_nat_of_pos _ (by linarith) n, Real.Gamma_nat_eq_factorial]
  unfold jacobiEndpointFactor
  have hG := (Real.Gamma_pos_of_pos (show 0 < α + 1 by linarith)).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hG, hf]

theorem classicalJacobi_eval_one (α β : ℝ) (n : ℕ) :
    (classicalJacobi α β n).eval 1 = jacobiEndpointFactor α n := by
  rw [classicalJacobi_eval, sub_self, zero_div,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp
  · intro j _ hj
    simp [zero_pow hj]

@[simp] theorem classicalJacobi_zero (α β : ℝ) : classicalJacobi α β 0 = 1 := by
  simp [classicalJacobi, jacobiShiftedSeries, jacobiEndpointFactor]

private theorem jacobiFiniteCoefficient_top_ne_zero (α β : ℝ) (n : ℕ)
    (hα : -1 < α) (hβ : -1 < β) : jacobiFiniteCoefficient α β n n ≠ 0 := by
  rcases n with _ | n
  · simp
  · unfold jacobiFiniteCoefficient
    rw [Nat.descFactorial_self]
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    have hpoch := ascPochhammer_pos (n + 1) ((n + 1 : ℕ) + α + β + 1 : ℝ) (by linarith)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (by exact_mod_cast Nat.factorial_ne_zero (n + 1))) hpoch.ne')
      (mul_ne_zero (ascPochhammer_pos _ _ (by linarith : 0 < α + 1)).ne'
        (by exact_mod_cast Nat.factorial_ne_zero (n + 1)))

theorem classicalJacobi_degree (α β : ℝ) (n : ℕ) (hα : -1 < α) (hβ : -1 < β) :
    (classicalJacobi α β n).degree = (n : WithBot ℕ) := by
  have hne : classicalJacobi α β n ≠ 0 := by
    intro h
    have hE := classicalJacobi_eval_one α β n
    rw [h, eval_zero] at hE
    exact (jacobiEndpointFactor_pos α n hα).ne' hE.symm
  have hs : (jacobiShiftedSeries α β n).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [jacobiShiftedSeries_coeff, ite_eq_right (not_le.mpr hk)]
    · rw [jacobiShiftedSeries_coeff, ite_eq_left le_rfl]
      exact jacobiFiniteCoefficient_top_ne_zero α β n hα hβ
  have hL : jacobiChangeOfVariable.natDegree = 1 := by
    unfold jacobiChangeOfVariable
    rw [natDegree_C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    rw [show (1 - X : ℝ[X]) = -(X - C 1) by rw [map_one]; ring, natDegree_neg, natDegree_X_sub_C]
  rw [degree_eq_natDegree hne, classicalJacobi, natDegree_C_mul (jacobiEndpointFactor_pos α n hα).ne',
    natDegree_comp, hs, hL, mul_one]

private theorem jacobiFiniteCoefficient_step (α β : ℝ) (n k : ℕ) (hα : -1 < α) (hk : k ≤ n) :
    ((k : ℝ) + 1) * ((k : ℝ) + α + 1) * jacobiFiniteCoefficient α β n (k + 1) +
      ((n : ℝ) - k) * ((n : ℝ) + k + α + β + 1) * jacobiFiniteCoefficient α β n k = 0 := by
  have hαk : 0 < α + 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha : (ascPochhammer ℝ k).eval (α + 1) ≠ 0 :=
    (ascPochhammer_pos _ _ (by linarith)).ne'
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold jacobiFiniteCoefficient
  rw [pow_succ, Nat.descFactorial_succ, Nat.factorial_succ, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
  push_cast
  rw [Nat.cast_sub hk]
  field_simp [ha, hf, hk1, hαk.ne']
  ring

private def jacobiShiftedOperator (α β : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (X - X ^ 2) * p.derivative.derivative + (C (α + 1) - C (α + β + 2) * X) * p.derivative

private theorem jacobiShiftedOperator_coeff (α β : ℝ) (p : ℝ[X]) (k : ℕ) :
    (jacobiShiftedOperator α β p).coeff k = ((k : ℝ) + 1) * ((k : ℝ) + α + 1) * p.coeff (k + 1) -
      (k : ℝ) * ((k : ℝ) + α + β + 1) * p.coeff k := by
  unfold jacobiShiftedOperator
  rw [sub_mul, sub_mul, coeff_add, coeff_sub, coeff_sub, mul_assoc (C _), coeff_C_mul, coeff_C_mul]
  obtain _ | _ | k := k
  · simp only [coeff_X_mul_zero, coeff_X_pow_mul', Nat.reduceLeDiff, ite_false, coeff_derivative,
      Nat.cast_zero, zero_mul, sub_zero, zero_add, one_mul, mul_one]
    ring
  · simp only [coeff_X_mul, coeff_X_pow_mul', Nat.reduceLeDiff, ite_false, coeff_derivative]
    ring
  · rw [coeff_X_mul, coeff_X_mul, coeff_X_pow_mul', ite_eq_left (by omega),
      show k + 1 + 1 - 2 = k by omega]
    simp only [coeff_derivative, Nat.cast_add, Nat.cast_one]
    ring

private theorem jacobiShiftedSeries_differential (α β : ℝ) (n : ℕ) (hα : -1 < α) :
    jacobiShiftedOperator α β (jacobiShiftedSeries α β n) +
      C ((n : ℝ) * ((n : ℝ) + α + β + 1)) * jacobiShiftedSeries α β n = 0 := by
  ext k
  rw [coeff_add, jacobiShiftedOperator_coeff, coeff_C_mul, coeff_zero,
    jacobiShiftedSeries_coeff, jacobiShiftedSeries_coeff]
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [ite_eq_left (by omega : k + 1 ≤ n), ite_eq_left hk.le]
    have h := jacobiFiniteCoefficient_step α β n k hα hk.le
    linear_combination h
  · simp only [Nat.not_succ_le_self, ite_false, le_rfl, ite_true, mul_zero, zero_sub]
    ring
  · rw [ite_eq_right (by omega : ¬ k + 1 ≤ n), ite_eq_right (not_le.mpr hk)]
    ring

private theorem jacobiChangeOfVariable_derivative : jacobiChangeOfVariable.derivative = C (-1 / 2 : ℝ) := by
  simp only [jacobiChangeOfVariable, derivative_C_mul, derivative_sub, derivative_one, derivative_X,
    zero_sub, mul_neg, mul_one, ← map_neg]
  congr 1
  ring

private theorem classicalJacobi_derivative_formula (α β : ℝ) (n : ℕ) :
    (classicalJacobi α β n).derivative =
      C (-(jacobiEndpointFactor α n) / 2) *
        (jacobiShiftedSeries α β n).derivative.comp jacobiChangeOfVariable := by
  rw [classicalJacobi, derivative_C_mul, derivative_comp, jacobiChangeOfVariable_derivative, ← mul_assoc,
    ← map_mul]
  congr 2
  ring

/-- Szegő's Jacobi differential equation (4.2.1), in the unshifted
coordinate and with the literal polynomial derivative. -/
theorem classicalJacobi_differential (α β : ℝ) (n : ℕ) (hα : -1 < α) (x : ℝ) :
    (1 - x ^ 2) * (classicalJacobi α β n).derivative.derivative.eval x +
      (β - α - (α + β + 2) * x) * (classicalJacobi α β n).derivative.eval x +
      (n : ℝ) * ((n : ℝ) + α + β + 1) * (classicalJacobi α β n).eval x = 0 := by
  have hL : jacobiChangeOfVariable.eval x = (1 - x) / 2 := by
    simp only [jacobiChangeOfVariable, eval_mul, eval_sub, eval_C, eval_one, eval_X]
    ring
  have h := congrArg (fun p : ℝ[X] => p.eval ((1 - x) / 2)) (jacobiShiftedSeries_differential α β n hα)
  simp only [jacobiShiftedOperator, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_zero] at h
  rw [show (classicalJacobi α β n).derivative.derivative =
      C (jacobiEndpointFactor α n / 4) *
        (jacobiShiftedSeries α β n).derivative.derivative.comp jacobiChangeOfVariable by
        rw [classicalJacobi_derivative_formula, derivative_C_mul, derivative_comp, jacobiChangeOfVariable_derivative,
          ← mul_assoc, ← map_mul]
        congr 2
        ring,
    classicalJacobi_derivative_formula]
  unfold classicalJacobi
  simp only [eval_mul, eval_C, eval_comp, hL]
  linear_combination jacobiEndpointFactor α n * h

private theorem ascPochhammer_succ_eval_left_real (n : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval x = x * (ascPochhammer ℝ n).eval (x + 1) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]

private theorem jacobiEndpointFactor_succ (α : ℝ) (n : ℕ) :
    jacobiEndpointFactor α (n + 1) = (α + 1) / ((n : ℝ) + 1) * jacobiEndpointFactor (α + 1) n := by
  unfold jacobiEndpointFactor
  rw [ascPochhammer_succ_eval_left_real, Nat.factorial_succ]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem jacobiFiniteCoefficient_derivative (α β : ℝ) (n k : ℕ) (hα : -1 < α) :
    ((k : ℝ) + 1) * jacobiFiniteCoefficient α β (n + 1) (k + 1) =
      (-((n : ℝ) + 1) * ((n : ℝ) + α + β + 2) / (α + 1)) *
        jacobiFiniteCoefficient (α + 1) (β + 1) n k := by
  have hα₀ : α + 1 ≠ 0 := by linarith
  have ha : (ascPochhammer ℝ k).eval (α + 1 + 1) ≠ 0 :=
    (ascPochhammer_pos _ _ (by linarith)).ne'
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold jacobiFiniteCoefficient
  rw [pow_succ, Nat.succ_descFactorial_succ, Nat.factorial_succ,
    ascPochhammer_succ_eval_left_real, ascPochhammer_succ_eval_left_real]
  push_cast
  rw [show (n : ℝ) + 1 + α + β + 1 + 1 = (n : ℝ) + (α + 1) + (β + 1) + 1 by ring]
  field_simp [ha, hf, hk, hα₀]
  ring

private theorem jacobiShiftedSeries_derivative (α β : ℝ) (n : ℕ) (hα : -1 < α) :
    (jacobiShiftedSeries α β (n + 1)).derivative =
      C (-((n : ℝ) + 1) * ((n : ℝ) + α + β + 2) / (α + 1)) *
        jacobiShiftedSeries (α + 1) (β + 1) n := by
  ext k
  rw [coeff_derivative, coeff_C_mul, jacobiShiftedSeries_coeff, jacobiShiftedSeries_coeff]
  by_cases hk : k ≤ n
  · rw [ite_eq_left (by omega : k + 1 ≤ n + 1), ite_eq_left hk, mul_comm]
    exact jacobiFiniteCoefficient_derivative α β n k hα
  · rw [ite_eq_right (by omega : ¬ k + 1 ≤ n + 1), ite_eq_right hk, zero_mul, mul_zero]

/-- The adjacent derivative identity in the Szegő normalization. -/
theorem classicalJacobi_derivative_succ (α β : ℝ) (n : ℕ) (hα : -1 < α) :
    (classicalJacobi α β (n + 1)).derivative =
      C (((n : ℝ) + α + β + 2) / 2) * classicalJacobi (α + 1) (β + 1) n := by
  rw [classicalJacobi_derivative_formula, jacobiShiftedSeries_derivative α β n hα,
    mul_comp, C_comp]
  unfold classicalJacobi
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    jacobiEndpointFactor_succ]
  congr 2
  field_simp [show α + 1 ≠ 0 by linarith, show (n : ℝ) + 1 ≠ 0 by positivity]

/-- The exact, unnormalized Jacobi density on its orthogonality interval. -/
def classicalJacobiWeight (α β x : ℝ) : ℝ := (1 - x) ^ α * (1 + x) ^ β

private theorem betaIntegrand_real (α β t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : ℂ) ^ ((((β + 1 : ℝ) : ℂ)) - 1) * (1 - (t : ℂ)) ^ ((((α + 1 : ℝ) : ℂ)) - 1) =
      ((t ^ β * (1 - t) ^ α : ℝ) : ℂ) := by
  rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_right,
    ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le),
    Complex.ofReal_mul]

private theorem betaIntegrand_integrable (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    IntegrableOn (fun t : ℝ => t ^ β * (1 - t) ^ α) (Ioo 0 1) := by
  have hβ' : 0 < (((β + 1 : ℝ) : ℂ)).re := by simpa only [Complex.ofReal_re] using (show 0 < β + 1 by linarith)
  have hα' : 0 < (((α + 1 : ℝ) : ℂ)).re := by simpa only [Complex.ofReal_re] using (show 0 < α + 1 by linarith)
  have hc := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    (Complex.betaIntegral_convergent hβ' hα')
  apply (Complex.reCLM.integrable_comp hc).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change (_ : ℂ).re = _
  rw [betaIntegrand_real α β t ht, Complex.ofReal_re]

private theorem betaIntegrand_integral (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    (∫ t in Ioo (0 : ℝ) 1, t ^ β * (1 - t) ^ α) =
      Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 2) := by
  have hβ' : 0 < (((β + 1 : ℝ) : ℂ)).re := by simpa only [Complex.ofReal_re] using (show 0 < β + 1 by linarith)
  have hα' : 0 < (((α + 1 : ℝ) : ℂ)).re := by simpa only [Complex.ofReal_re] using (show 0 < α + 1 by linarith)
  have h := Complex.betaIntegral_eq_Gamma_mul_div _ _ hβ' hα'
  unfold Complex.betaIntegral at h
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo] at h
  have hI : (∫ t in Ioo (0 : ℝ) 1,
      (t : ℂ) ^ ((((β + 1 : ℝ) : ℂ)) - 1) * (1 - (t : ℂ)) ^ ((((α + 1 : ℝ) : ℂ)) - 1)) =
      ∫ t in Ioo (0 : ℝ) 1, ((t ^ β * (1 - t) ^ α : ℝ) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact betaIntegrand_real α β t ht
  rw [hI, integral_complex_ofReal, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div] at h
  have he : β + 1 + (α + 1) = α + β + 2 := by ring
  rw [he] at h
  rw [mul_comm (Real.Gamma (α + 1))]
  exact Complex.ofReal_injective h

private def jacobiAffine (t : ℝ) : ℝ := 2 * t - 1

private theorem jacobiAffine_image : jacobiAffine '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by unfold jacobiAffine; linarith [ht.1], by unfold jacobiAffine; linarith [ht.2]⟩
  · intro hx
    refine ⟨(x + 1) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    unfold jacobiAffine
    ring

private theorem jacobiAffine_injOn : InjOn jacobiAffine (Ioo (0 : ℝ) 1) := by
  intro t _ u _ h
  unfold jacobiAffine at h
  linarith

private theorem jacobiAffine_deriv (t : ℝ) : HasDerivAt jacobiAffine 2 t := by
  change HasDerivAt (fun x : ℝ => 2 * x - 1) 2 t
  simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul 2).sub_const 1

private theorem jacobiAffine_weight (α β t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    |(2 : ℝ)| * classicalJacobiWeight α β (jacobiAffine t) =
      (2 : ℝ) ^ (α + β + 1) * (t ^ β * (1 - t) ^ α) := by
  unfold jacobiAffine classicalJacobiWeight
  rw [show 1 - (2 * t - 1) = 2 * (1 - t) by ring, show 1 + (2 * t - 1) = 2 * t by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr ht.2.le),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.1.le,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

theorem integrableOn_classicalJacobiWeight (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    IntegrableOn (classicalJacobiWeight α β) (Ioo (-1 : ℝ) 1) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Ioo (0 : ℝ) 1) measurableSet_Ioo (fun t _ => (jacobiAffine_deriv t).hasDerivWithinAt)
    jacobiAffine_injOn (classicalJacobiWeight α β)
  rw [jacobiAffine_image] at h
  apply h.mpr
  apply ((betaIntegrand_integrable α β hα hβ).const_mul ((2 : ℝ) ^ (α + β + 1))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (jacobiAffine_weight α β t ht).symm

theorem integral_classicalJacobiWeight (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    (∫ x in Ioo (-1 : ℝ) 1, classicalJacobiWeight α β x) =
      (2 : ℝ) ^ (α + β + 1) * (Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 2)) := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (s := Ioo (0 : ℝ) 1) measurableSet_Ioo (fun t _ => (jacobiAffine_deriv t).hasDerivWithinAt)
    jacobiAffine_injOn (classicalJacobiWeight α β)
  rw [jacobiAffine_image] at h
  rw [h, ← betaIntegrand_integral α β hα hβ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact jacobiAffine_weight α β t ht

theorem integrableOn_classicalJacobi_pair (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) (p q : ℝ[X]) :
    IntegrableOn (fun x : ℝ => p.eval x * q.eval x * classicalJacobiWeight α β x) (Ioo (-1 : ℝ) 1) :=
  IntegrableOn.continuousOn_mul_of_subset (p.continuous.mul q.continuous).continuousOn
    (integrableOn_classicalJacobiWeight α β hα hβ) isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self

theorem classicalJacobiWeight_raise (α β x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    classicalJacobiWeight (α + 1) (β + 1) x = (1 - x ^ 2) * classicalJacobiWeight α β x := by
  have h₁ : 0 < 1 - x := sub_pos.mpr hx.2
  have h₂ : 0 < 1 + x := by linarith [hx.1]
  unfold classicalJacobiWeight
  rw [Real.rpow_add h₁, Real.rpow_add h₂, Real.rpow_one, Real.rpow_one]
  ring

private theorem continuous_classicalJacobiWeight_raise (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    Continuous (classicalJacobiWeight (α + 1) (β + 1)) :=
  ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by linarith))).mul
    ((continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by linarith)))

private theorem classicalJacobiWeight_raise_endpoints (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    classicalJacobiWeight (α + 1) (β + 1) (-1) = 0 ∧
      classicalJacobiWeight (α + 1) (β + 1) 1 = 0 := by
  unfold classicalJacobiWeight
  constructor
  · rw [add_neg_cancel, Real.zero_rpow (by linarith : β + 1 ≠ 0), mul_zero]
  · rw [sub_self, Real.zero_rpow (by linarith : α + 1 ≠ 0), zero_mul]

private theorem hasDerivAt_classicalJacobiWeight_raise (α β x : ℝ)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (classicalJacobiWeight (α + 1) (β + 1))
      ((β - α - (α + β + 2) * x) * classicalJacobiWeight α β x) x := by
  have h₁ : 0 < 1 - x := sub_pos.mpr hx.2
  have h₂ : 0 < 1 + x := by linarith [hx.1]
  have h₁d := (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl h₁.ne')).comp x
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
  have h₂d := (Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl h₂.ne')).comp x
    ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))
  have h := h₁d.mul h₂d
  change HasDerivAt (classicalJacobiWeight (α + 1) (β + 1)) _ x at h
  convert h using 1
  simp only [classicalJacobiWeight, Function.comp_apply, zero_sub, zero_add,
    add_sub_cancel_right, mul_one, Real.rpow_add h₁, Real.rpow_add h₂, Real.rpow_one]
  ring

/-- Integration by parts for the exact orthogonal weight. Both endpoint
terms vanish because the raised exponents are positive. -/
theorem classicalJacobi_green (α β : ℝ) (n : ℕ) (hα : -1 < α) (hβ : -1 < β) (p : ℝ[X]) :
    (∫ x in Ioo (-1 : ℝ) 1, p.derivative.eval x * (classicalJacobi α β n).derivative.eval x *
      classicalJacobiWeight (α + 1) (β + 1) x) =
      ((n : ℝ) * ((n : ℝ) + α + β + 1)) *
        ∫ x in Ioo (-1 : ℝ) 1, p.eval x * (classicalJacobi α β n).eval x * classicalJacobiWeight α β x := by
  let P := classicalJacobi α β n
  let W := classicalJacobiWeight α β
  let V := classicalJacobiWeight (α + 1) (β + 1)
  let eigN := (n : ℝ) * ((n : ℝ) + α + β + 1)
  let F (x : ℝ) : ℝ := p.eval x * P.derivative.eval x * V x
  let A (x : ℝ) : ℝ := p.derivative.eval x * P.derivative.eval x * V x
  let B (x : ℝ) : ℝ := eigN * (p.eval x * P.eval x * W x)
  have hcont : ContinuousOn F (Icc (-1 : ℝ) 1) :=
    ((p.continuous.mul P.derivative.continuous).mul
      (continuous_classicalJacobiWeight_raise α β hα hβ)).continuousOn
  have hiA : IntegrableOn A (Ioo (-1 : ℝ) 1) :=
    integrableOn_classicalJacobi_pair (α + 1) (β + 1) (by linarith) (by linarith) p.derivative P.derivative
  have hiB : IntegrableOn B (Ioo (-1 : ℝ) 1) :=
    (integrableOn_classicalJacobi_pair α β hα hβ p P).const_mul eigN
  have hd (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt F (A x - B x) x := by
    have hV := hasDerivAt_classicalJacobiWeight_raise α β x hx
    have h := ((p.hasDerivAt x).mul (P.derivative.hasDerivAt x)).mul hV
    convert h using 1
    change p.derivative.eval x * P.derivative.eval x * V x - eigN * (p.eval x * P.eval x * W x) =
      (p.derivative.eval x * P.derivative.eval x + p.eval x * P.derivative.derivative.eval x) * V x +
        p.eval x * P.derivative.eval x * ((β - α - (α + β + 2) * x) * W x)
    have hVW : V x = (1 - x ^ 2) * W x := classicalJacobiWeight_raise α β x hx
    rw [hVW]
    have hODE := classicalJacobi_differential α β n hα x
    change (1 - x ^ 2) * P.derivative.derivative.eval x + (β - α - (α + β + 2) * x) *
      P.derivative.eval x + eigN * P.eval x = 0 at hODE
    linear_combination -p.eval x * W x * hODE
  have hI : IntervalIntegrable (fun x => A x - B x) volume (-1 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr (hiA.sub hiB)
  have hEnds := classicalJacobiWeight_raise_endpoints α β hα hβ
  have hl : F (-1) = 0 := by unfold F V; rw [hEnds.1, mul_zero]
  have hr : F 1 = 0 := by unfold F V; rw [hEnds.2, mul_zero]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hcont hd hI
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
    hl, hr, sub_zero, integral_sub hiA hiB] at hFTC
  have he := sub_eq_zero.mp hFTC
  unfold B at he
  rw [integral_const_mul] at he
  exact he

theorem classicalJacobi_orthogonal (α β : ℝ) (m n : ℕ) (hα : -1 < α) (hβ : -1 < β)
    (hmn : m ≠ n) :
    (∫ x in Ioo (-1 : ℝ) 1, (classicalJacobi α β m).eval x * (classicalJacobi α β n).eval x *
      classicalJacobiWeight α β x) = 0 := by
  let P := classicalJacobi α β m
  let Q := classicalJacobi α β n
  let eigenvalue (k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) + α + β + 1)
  let J (p q : ℝ[X]) : ℝ := ∫ x in Ioo (-1 : ℝ) 1, p.eval x * q.eval x * classicalJacobiWeight α β x
  let D (p q : ℝ[X]) : ℝ :=
    ∫ x in Ioo (-1 : ℝ) 1, p.derivative.eval x * q.derivative.eval x * classicalJacobiWeight (α + 1) (β + 1) x
  have hp : D P Q = eigenvalue n * J P Q := classicalJacobi_green α β n hα hβ P
  have hq : D Q P = eigenvalue m * J Q P := classicalJacobi_green α β m hα hβ Q
  have hD : D Q P = D P Q := by unfold D; simp only [mul_comm (Q.derivative.eval _)]
  have hJ : J Q P = J P Q := by unfold J; simp only [mul_comm (Q.eval _)]
  rw [hD, hJ] at hq
  have hEigen : eigenvalue n - eigenvalue m ≠ 0 := by
    have hc : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn.symm)
    have hsum : (1 : ℝ) ≤ (n : ℝ) + (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + m)
    have hp : 0 < (n : ℝ) + (m : ℝ) + α + β + 1 := by linarith
    unfold eigenvalue
    rw [show (n : ℝ) * ((n : ℝ) + α + β + 1) - (m : ℝ) * ((m : ℝ) + α + β + 1) =
      ((n : ℝ) - m) * ((n : ℝ) + (m : ℝ) + α + β + 1) by ring]
    exact mul_ne_zero hc hp.ne'
  have he : (eigenvalue n - eigenvalue m) * J P Q = 0 := by
    rw [sub_mul, ← hp, ← hq, sub_self]
  exact (mul_eq_zero.mp he).resolve_left hEigen

/-- Squared norm for the literal, unnormalized Jacobi weight. -/
def classicalJacobiSqNorm (α β : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioo (-1 : ℝ) 1, (classicalJacobi α β n).eval x ^ 2 * classicalJacobiWeight α β x

theorem classicalJacobiSqNorm_zero (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    classicalJacobiSqNorm α β 0 =
      (2 : ℝ) ^ (α + β + 1) * (Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 2)) := by
  rw [classicalJacobiSqNorm, classicalJacobi_zero]
  simpa only [eval_one, one_pow, one_mul] using integral_classicalJacobiWeight α β hα hβ

theorem classicalJacobiSqNorm_succ (α β : ℝ) (n : ℕ) (hα : -1 < α) (hβ : -1 < β) :
    classicalJacobiSqNorm α β (n + 1) =
      ((n : ℝ) + α + β + 2) / (4 * ((n : ℝ) + 1)) * classicalJacobiSqNorm (α + 1) (β + 1) n := by
  let P := classicalJacobi α β (n + 1)
  let Q := classicalJacobi (α + 1) (β + 1) n
  let b := (n : ℝ) + α + β + 2
  have hb : 0 < b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd : P.derivative = C (b / 2) * Q := classicalJacobi_derivative_succ α β n hα
  have h := classicalJacobi_green α β (n + 1) hα hβ P
  rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + α + β + 1 = b by dsimp [b]; ring] at h
  change (∫ x in Ioo (-1 : ℝ) 1, P.derivative.eval x * P.derivative.eval x *
      classicalJacobiWeight (α + 1) (β + 1) x) =
      ((n : ℝ) + 1) * b * (∫ x in Ioo (-1 : ℝ) 1, P.eval x * P.eval x * classicalJacobiWeight α β x) at h
  have hP : (∫ x in Ioo (-1 : ℝ) 1, P.eval x * P.eval x * classicalJacobiWeight α β x) =
      classicalJacobiSqNorm α β (n + 1) := by simp only [classicalJacobiSqNorm, pow_two, P]
  rw [hP, hd] at h
  simp only [eval_C_mul] at h
  have hI : (∫ x in Ioo (-1 : ℝ) 1, b / 2 * Q.eval x * (b / 2 * Q.eval x) *
      classicalJacobiWeight (α + 1) (β + 1) x) =
      (b / 2) ^ 2 * classicalJacobiSqNorm (α + 1) (β + 1) n := by
    unfold classicalJacobiSqNorm
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change _ = (b / 2) ^ 2 * (Q.eval x ^ 2 * classicalJacobiWeight (α + 1) (β + 1) x)
    ring
  rw [hI] at h
  change classicalJacobiSqNorm α β (n + 1) = b / (4 * ((n : ℝ) + 1)) *
    classicalJacobiSqNorm (α + 1) (β + 1) n
  apply mul_left_cancel₀ (mul_ne_zero hn.ne' hb.ne')
  rw [← h]
  field_simp [hn.ne', hb.ne']
  ring

private theorem jacobiGamma_two : Real.Gamma 2 = 1 := by
  simp

private theorem jacobiNorm_rpow_shift (α β : ℝ) :
    (2 : ℝ) ^ ((α + 1) + (β + 1) + 1) = 4 * (2 : ℝ) ^ (α + β + 1) := by
  rw [show (α + 1) + (β + 1) + 1 = 2 + (α + β + 1) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
  norm_num

private theorem classicalJacobiSqNorm_gamma_succ (α β : ℝ) (n : ℕ)
    (hα : -1 < α) (hβ : -1 < β) :
    classicalJacobiSqNorm α β (n + 1) = (2 : ℝ) ^ (α + β + 1) *
      Real.Gamma ((n : ℝ) + α + 2) * Real.Gamma ((n : ℝ) + β + 2) /
      ((2 * (n : ℝ) + α + β + 3) * Real.Gamma ((n : ℝ) + 2) * Real.Gamma ((n : ℝ) + α + β + 2)) := by
  induction n generalizing α β with
  | zero =>
    rw [classicalJacobiSqNorm_succ α β 0 hα hβ,
      classicalJacobiSqNorm_zero (α + 1) (β + 1) (by linarith) (by linarith), jacobiNorm_rpow_shift]
    simp only [Nat.cast_zero, zero_add, jacobiGamma_two, mul_one]
    rw [show α + 1 + 1 = α + 2 by ring, show β + 1 + 1 = β + 2 by ring,
      show α + 1 + (β + 1) + 2 = ((α + β + 2) + 1) + 1 by ring,
      Real.Gamma_add_one (show (α + β + 2) + 1 ≠ 0 by linarith),
      Real.Gamma_add_one (show α + β + 2 ≠ 0 by linarith)]
    have hG : Real.Gamma (α + β + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hG, show α + β + 2 ≠ 0 by linarith, show α + β + 3 ≠ 0 by linarith]
    ring_nf
    field_simp [show 3 + α + β ≠ 0 by linarith]
    ring
  | succ n ih =>
    rw [classicalJacobiSqNorm_succ α β (n + 1) hα hβ,
      ih (α + 1) (β + 1) (by linarith) (by linarith), jacobiNorm_rpow_shift]
    push_cast
    let a := (n : ℝ)
    have ha : 0 ≤ a := Nat.cast_nonneg n
    change ((a + 1 + α + β + 2) / (4 * (a + 1 + 1))) *
      (4 * (2 : ℝ) ^ (α + β + 1) * Real.Gamma (a + (α + 1) + 2) *
        Real.Gamma (a + (β + 1) + 2) /
          ((2 * a + (α + 1) + (β + 1) + 3) * Real.Gamma (a + 2) * Real.Gamma (a + (α + 1) + (β + 1) + 2))) =
      (2 : ℝ) ^ (α + β + 1) * Real.Gamma (a + 1 + α + 2) * Real.Gamma (a + 1 + β + 2) /
        ((2 * (a + 1) + α + β + 3) * Real.Gamma (a + 1 + 2) * Real.Gamma (a + 1 + α + β + 2))
    rw [show a + (α + 1) + 2 = a + 1 + α + 2 by ring,
      show a + (β + 1) + 2 = a + 1 + β + 2 by ring,
      show 2 * a + (α + 1) + (β + 1) + 3 = 2 * (a + 1) + α + β + 3 by ring,
      show a + (α + 1) + (β + 1) + 2 = (a + 1 + α + β + 2) + 1 by ring,
      show a + 1 + α + β + 2 = a + α + β + 3 by ring,
      show a + 1 + 2 = (a + 2) + 1 by ring, show a + 1 + 1 = a + 2 by ring,
      Real.Gamma_add_one (show a + α + β + 3 ≠ 0 by linarith),
      Real.Gamma_add_one (show a + 2 ≠ 0 by linarith)]
    have hG₁ : Real.Gamma (a + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG₂ : Real.Gamma (a + α + β + 3) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hG₁, hG₂, show a + 2 ≠ 0 by linarith,
      show a + α + β + 3 ≠ 0 by linarith, show 2 * (a + 1) + α + β + 3 ≠ 0 by linarith]

/-- Szegő's Gamma normalization for each positive Jacobi degree. -/
theorem classicalJacobiSqNorm_eq_gamma (α β : ℝ) (n : ℕ)
    (hα : -1 < α) (hβ : -1 < β) (hn : 0 < n) :
    classicalJacobiSqNorm α β n = (2 : ℝ) ^ (α + β + 1) *
      Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
      ((2 * (n : ℝ) + α + β + 1) * Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + α + β + 1)) := by
  rcases n with _ | n
  · omega
  push_cast
  rw [show (n : ℝ) + 1 + α + 1 = (n : ℝ) + α + 2 by ring,
    show (n : ℝ) + 1 + β + 1 = (n : ℝ) + β + 2 by ring,
    show 2 * ((n : ℝ) + 1) + α + β + 1 = 2 * (n : ℝ) + α + β + 3 by ring,
    show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
    show (n : ℝ) + 1 + α + β + 1 = (n : ℝ) + α + β + 2 by ring]
  exact classicalJacobiSqNorm_gamma_succ α β n hα hβ

theorem classicalJacobiSqNorm_pos (α β : ℝ) (n : ℕ) (hα : -1 < α) (hβ : -1 < β) :
    0 < classicalJacobiSqNorm α β n := by
  rcases n with _ | n
  · rw [classicalJacobiSqNorm_zero α β hα hβ]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
        (Real.Gamma_pos_of_pos (by linarith)))
  · rw [classicalJacobiSqNorm_eq_gamma α β (n + 1) hα hβ (by omega)]
    have hN : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
    exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (mul_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith)))
        (Real.Gamma_pos_of_pos (by linarith)))

/-- The classical Jacobi polynomials with the exact unit norm used in
Golinskii's parity formulas. -/
def orthonormalClassicalJacobi (α β : ℝ) (n : ℕ) : ℝ[X] :=
  C (Real.sqrt (classicalJacobiSqNorm α β n))⁻¹ * classicalJacobi α β n

theorem orthonormalClassicalJacobi_degree (α β : ℝ) (n : ℕ) (hα : -1 < α) (hβ : -1 < β) :
    (orthonormalClassicalJacobi α β n).degree = (n : WithBot ℕ) := by
  unfold orthonormalClassicalJacobi
  have hn : (Real.sqrt (classicalJacobiSqNorm α β n))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (classicalJacobiSqNorm_pos α β n hα hβ)).ne'
  rw [degree_C_mul hn, classicalJacobi_degree α β n hα hβ]

theorem orthonormalClassicalJacobi_orthonormal (α β : ℝ) (m n : ℕ)
    (hα : -1 < α) (hβ : -1 < β) :
    (∫ x in Ioo (-1 : ℝ) 1, (orthonormalClassicalJacobi α β m).eval x *
      (orthonormalClassicalJacobi α β n).eval x * classicalJacobiWeight α β x) =
      if m = n then 1 else 0 := by
  let d (k : ℕ) := (Real.sqrt (classicalJacobiSqNorm α β k))⁻¹
  let P := classicalJacobi α β
  have h : (∫ x in Ioo (-1 : ℝ) 1, (orthonormalClassicalJacobi α β m).eval x *
      (orthonormalClassicalJacobi α β n).eval x * classicalJacobiWeight α β x) =
      (d m * d n) * ∫ x in Ioo (-1 : ℝ) 1, (P m).eval x * (P n).eval x * classicalJacobiWeight α β x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [orthonormalClassicalJacobi, eval_C_mul, P, d]
    ring
  rw [h]
  rcases eq_or_ne m n with rfl | hmn
  · have hN := classicalJacobiSqNorm_pos α β m hα hβ
    rw [ite_eq_left rfl]
    simp_rw [← pow_two]
    change (d m) ^ 2 * classicalJacobiSqNorm α β m = 1
    rw [show (d m) ^ 2 = (classicalJacobiSqNorm α β m)⁻¹ by
      unfold d
      rw [inv_pow, Real.sq_sqrt hN.le], inv_mul_cancel₀ hN.ne']
  · rw [ite_eq_right hmn, classicalJacobi_orthogonal α β m n hα hβ hmn, mul_zero]

theorem orthonormalClassicalJacobi_eval (α β : ℝ) (n : ℕ) (x : ℝ) :
    (orthonormalClassicalJacobi α β n).eval x =
      ((Real.sqrt (classicalJacobiSqNorm α β n))⁻¹ * jacobiEndpointFactor α n) *
        ∑ k ∈ Finset.range (n + 1), jacobiFiniteCoefficient α β n k * ((1 - x) / 2) ^ k := by
  simp only [orthonormalClassicalJacobi, eval_C_mul, classicalJacobi_eval, mul_assoc]

theorem orthonormalClassicalJacobi_eval_one (α β : ℝ) (n : ℕ) :
    (orthonormalClassicalJacobi α β n).eval 1 =
      jacobiEndpointFactor α n / Real.sqrt (classicalJacobiSqNorm α β n) := by
  rw [orthonormalClassicalJacobi, eval_C_mul, classicalJacobi_eval_one, div_eq_mul_inv, mul_comm]

theorem orthonormalClassicalJacobi_eval_ascPochhammer (α β : ℝ) (n : ℕ) (x : ℝ) :
    (orthonormalClassicalJacobi α β n).eval x =
      ((Real.sqrt (classicalJacobiSqNorm α β n))⁻¹ * jacobiEndpointFactor α n) *
        ∑ k ∈ Finset.range (n + 1),
          (ascPochhammer ℝ k).eval (-(n : ℝ)) *
            (ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) * ((1 - x) / 2) ^ k /
            ((ascPochhammer ℝ k).eval (α + 1) * (k.factorial : ℝ)) := by
  simp only [orthonormalClassicalJacobi, eval_C_mul, classicalJacobi_eval_ascPochhammer, mul_assoc]

/-- The normalized polynomial satisfies the same Jacobi differential equation. -/
theorem orthonormalClassicalJacobi_differential (α β : ℝ) (n : ℕ) (hα : -1 < α) (x : ℝ) :
    (1 - x ^ 2) * (orthonormalClassicalJacobi α β n).derivative.derivative.eval x +
      (β - α - (α + β + 2) * x) * (orthonormalClassicalJacobi α β n).derivative.eval x +
      (n : ℝ) * ((n : ℝ) + α + β + 1) * (orthonormalClassicalJacobi α β n).eval x = 0 := by
  have h := classicalJacobi_differential α β n hα x
  simp only [orthonormalClassicalJacobi, derivative_C_mul, eval_C_mul]
  linear_combination (Real.sqrt (classicalJacobiSqNorm α β n))⁻¹ * h

/-- The derivative series for the right endpoint, with the two shifted
Jacobi parameters and the original polynomial's normalization. -/
theorem orthonormalClassicalJacobi_derivative_eval_succ (α β : ℝ) (n : ℕ) (hα : -1 < α) (x : ℝ) :
    (orthonormalClassicalJacobi α β (n + 1)).derivative.eval x =
      ((Real.sqrt (classicalJacobiSqNorm α β (n + 1)))⁻¹ * (((n : ℝ) + α + β + 2) / 2) *
        jacobiEndpointFactor (α + 1) n) *
        ∑ k ∈ Finset.range (n + 1),
          jacobiFiniteCoefficient (α + 1) (β + 1) n k * ((1 - x) / 2) ^ k := by
  simp only [orthonormalClassicalJacobi, derivative_C_mul, classicalJacobi_derivative_succ α β n hα,
    eval_C_mul, classicalJacobi_eval, mul_assoc]

theorem orthonormalClassicalJacobi_derivative_eval_ascPochhammer (α β : ℝ) (n : ℕ)
    (hα : -1 < α) (x : ℝ) :
    (orthonormalClassicalJacobi α β (n + 1)).derivative.eval x =
      ((Real.sqrt (classicalJacobiSqNorm α β (n + 1)))⁻¹ * (((n : ℝ) + α + β + 2) / 2) *
        jacobiEndpointFactor (α + 1) n) *
        ∑ k ∈ Finset.range (n + 1),
          (ascPochhammer ℝ k).eval (-(n : ℝ)) *
            (ascPochhammer ℝ k).eval ((n : ℝ) + (α + 1) + (β + 1) + 1) * ((1 - x) / 2) ^ k /
            ((ascPochhammer ℝ k).eval ((α + 1) + 1) * (k.factorial : ℝ)) := by
  simp only [orthonormalClassicalJacobi, derivative_C_mul, classicalJacobi_derivative_succ α β n hα,
    eval_C_mul, classicalJacobi_eval_ascPochhammer, mul_assoc]

private theorem integral_jacobiInterval_neg (f : ℝ → ℝ) :
    (∫ x in Ioo (-1 : ℝ) 1, f (-x)) = ∫ x in Ioo (-1 : ℝ) 1, f x := by
  have hImage : (fun x : ℝ => -x) '' Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · intro hx
      exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, neg_neg x⟩
  have hDer (x : ℝ) : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioo (-1 : ℝ) 1) measurableSet_Ioo
    (fun x _ => (hDer x).hasDerivWithinAt) (fun _ _ _ _ hEq => neg_injective hEq) f
  simpa only [hImage, abs_neg, abs_one, one_smul] using h.symm

private theorem classicalJacobi_integral_zero_of_pos (α β : ℝ) (n : ℕ)
    (hα : -1 < α) (hβ : -1 < β) (hn : 0 < n) :
    (∫ x in Ioo (-1 : ℝ) 1, (classicalJacobi α β n).eval x * classicalJacobiWeight α β x) = 0 := by
  simpa only [classicalJacobi_zero, eval_one, mul_one] using
    classicalJacobi_orthogonal α β n 0 hα hβ (Nat.ne_of_gt hn)

private theorem classicalJacobiWeight_neg_swap (α β x : ℝ) :
    classicalJacobiWeight β α (-x) = classicalJacobiWeight α β x := by
  unfold classicalJacobiWeight
  rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

/-- Reflection exchanges the two Jacobi exponents, including their
classical endpoint normalization. -/
theorem classicalJacobi_reflect (α β : ℝ) (n : ℕ) (hα : -1 < α) (hβ : -1 < β) :
    C ((-1 : ℝ) ^ n) * (classicalJacobi β α n).comp (-X) = classicalJacobi α β n := by
  induction n generalizing α β with
  | zero => simp
  | succ n ih =>
    let P := classicalJacobi α β (n + 1)
    let R := C ((-1 : ℝ) ^ (n + 1)) * (classicalJacobi β α (n + 1)).comp (-X)
    let b := ((n : ℝ) + α + β + 2) / 2
    have hSwap : ((n : ℝ) + β + α + 2) / 2 = b := by dsimp [b]; ring
    have hDer : R.derivative = P.derivative := by
      unfold R P
      rw [derivative_C_mul, derivative_comp, derivative_neg, derivative_X,
        classicalJacobi_derivative_succ β α n hβ, classicalJacobi_derivative_succ α β n hα,
        hSwap, mul_comp, C_comp, pow_succ]
      change C (((-1 : ℝ) ^ n) * -1) * (-1 *
        (C b * (classicalJacobi (β + 1) (α + 1) n).comp (-X))) =
        C b * classicalJacobi (α + 1) (β + 1) n
      rw [← ih (α + 1) (β + 1) (by linarith) (by linarith)]
      simp only [map_mul, map_neg, map_one]
      ring
    let D := R - P
    have hD : D.derivative = 0 := by rw [show D = R - P from rfl, derivative_sub, hDer, sub_self]
    have hC : D = C (D.coeff 0) := eq_C_of_derivative_eq_zero hD
    have hP : (∫ x in Ioo (-1 : ℝ) 1, P.eval x * classicalJacobiWeight α β x) = 0 :=
      classicalJacobi_integral_zero_of_pos α β (n + 1) hα hβ (by omega)
    have hR : (∫ x in Ioo (-1 : ℝ) 1, R.eval x * classicalJacobiWeight α β x) = 0 := by
      have hf : (∫ x in Ioo (-1 : ℝ) 1, R.eval x * classicalJacobiWeight α β x) =
          (-1 : ℝ) ^ (n + 1) * ∫ x in Ioo (-1 : ℝ) 1,
            (classicalJacobi β α (n + 1)).eval (-x) * classicalJacobiWeight β α (-x) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        simp only [R, eval_C_mul, eval_comp, eval_neg, eval_X, classicalJacobiWeight_neg_swap, mul_assoc]
      rw [hf, integral_jacobiInterval_neg (fun x =>
        (classicalJacobi β α (n + 1)).eval x * classicalJacobiWeight β α x),
        classicalJacobi_integral_zero_of_pos β α (n + 1) hβ hα (by omega), mul_zero]
    have hi (p : ℝ[X]) : IntegrableOn (fun x => p.eval x * classicalJacobiWeight α β x)
        (Ioo (-1 : ℝ) 1) := by
      simpa only [eval_one, mul_one] using integrableOn_classicalJacobi_pair α β hα hβ p 1
    have hI : (∫ x in Ioo (-1 : ℝ) 1, D.eval x * classicalJacobiWeight α β x) = 0 := by
      simp only [D, eval_sub, sub_mul]
      rw [integral_sub (hi R) (hi P), hR, hP, sub_zero]
    rw [hC] at hI
    simp only [eval_C, integral_const_mul] at hI
    have hmass : 0 < ∫ x in Ioo (-1 : ℝ) 1, classicalJacobiWeight α β x := by
      have hh := classicalJacobiSqNorm_pos α β 0 hα hβ
      simpa only [classicalJacobiSqNorm, classicalJacobi_zero, eval_one, one_pow, one_mul] using hh
    have hd0 : D.coeff 0 = 0 := (mul_eq_zero.mp hI).resolve_right hmass.ne'
    rw [hd0, map_zero] at hC
    exact sub_eq_zero.mp hC

theorem classicalJacobi_eval_reflect (α β : ℝ) (n : ℕ) (hα : -1 < α) (hβ : -1 < β)
    (x : ℝ) : (classicalJacobi α β n).eval (-x) = (-1 : ℝ) ^ n * (classicalJacobi β α n).eval x := by
  have h := congrArg (fun p : ℝ[X] => p.eval (-x)) (classicalJacobi_reflect α β n hα hβ)
  simpa only [eval_C_mul, eval_comp, eval_neg, eval_X, neg_neg] using h.symm

theorem classicalJacobiSqNorm_swap (α β : ℝ) (n : ℕ) (hα : -1 < α) (hβ : -1 < β) :
    classicalJacobiSqNorm α β n = classicalJacobiSqNorm β α n := by
  rcases eq_zero_or_pos n with rfl | hn
  · rw [classicalJacobiSqNorm_zero α β hα hβ, classicalJacobiSqNorm_zero β α hβ hα,
      show α + β + 1 = β + α + 1 by ring, show α + β + 2 = β + α + 2 by ring]
    ring
  · rw [classicalJacobiSqNorm_eq_gamma α β n hα hβ hn, classicalJacobiSqNorm_eq_gamma β α n hβ hα hn,
      show α + β + 1 = β + α + 1 by ring,
      show 2 * (n : ℝ) + α + β + 1 = 2 * (n : ℝ) + β + α + 1 by ring,
      show (n : ℝ) + α + β + 1 = (n : ℝ) + β + α + 1 by ring]
    ring

theorem orthonormalClassicalJacobi_eval_reflect (α β : ℝ) (n : ℕ) (hα : -1 < α) (hβ : -1 < β)
    (x : ℝ) : (orthonormalClassicalJacobi α β n).eval (-x) =
      (-1 : ℝ) ^ n * (orthonormalClassicalJacobi β α n).eval x := by
  simp only [orthonormalClassicalJacobi, eval_C_mul, classicalJacobi_eval_reflect α β n hα hβ,
    classicalJacobiSqNorm_swap α β n hα hβ]
  ring

theorem orthonormalClassicalJacobi_derivative_eval_reflect (α β : ℝ) (n : ℕ)
    (hα : -1 < α) (hβ : -1 < β) (x : ℝ) :
    (orthonormalClassicalJacobi α β n).derivative.eval (-x) =
      -((-1 : ℝ) ^ n) * (orthonormalClassicalJacobi β α n).derivative.eval x := by
  let P := orthonormalClassicalJacobi α β n
  let Q := orthonormalClassicalJacobi β α n
  have hPQ : (fun t : ℝ => P.eval (-t)) = (fun t : ℝ => (-1 : ℝ) ^ n * Q.eval t) :=
    funext (orthonormalClassicalJacobi_eval_reflect α β n hα hβ)
  have hP := ((P.hasDerivAt (-x)).comp x (hasDerivAt_id x).neg).deriv
  have hQ := ((Q.hasDerivAt x).const_mul ((-1 : ℝ) ^ n)).deriv
  change deriv (fun t : ℝ => P.eval (-t)) x = P.derivative.eval (-x) * (-1) at hP
  rw [hPQ, hQ] at hP
  change P.derivative.eval (-x) = -((-1 : ℝ) ^ n) * Q.derivative.eval x
  linear_combination hP

end ISDE
