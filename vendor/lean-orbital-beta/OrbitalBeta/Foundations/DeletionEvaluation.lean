module

public import OrbitalBeta.Foundations.FiniteBottomLaw



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

theorem rowPolynomial_eval {N : ℕ} (b : Row N) (z : ℝ) :
    (rowPolynomial b).eval z = ∏ i, (z-b.val i) := by
  simp [rowPolynomial, Polynomial.eval_prod]

theorem deletionPolynomial_eval {N : ℕ} (b : Row (N+1)) (w : Fin (N+1) → ℝ) (z : ℝ) :
    (deletionPolynomial b w).eval z =
      ∑ j, w j * ∏ i ∈ Finset.univ.erase j, (z-b.val i) := by
  simp [deletionPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_prod]

theorem measurable_rowPolynomial_eval (N : ℕ) (z : ℝ) :
    Measurable (fun b : Row N => (rowPolynomial b).eval z) := by
  simp_rw [rowPolynomial_eval]
  exact Finset.measurable_fun_prod _ fun i _ =>
    measurable_const.sub ((measurable_pi_apply i).comp measurable_subtype_coe)

theorem measurable_deletionPolynomial_eval {N : ℕ} (b : Row (N+1)) (z : ℝ) :
    Measurable (fun w => (deletionPolynomial b w).eval z) := by
  simp_rw [deletionPolynomial_eval]
  exact Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).mul_const _

theorem weightedRoot_polynomial (N : ℕ) (hex : WeightedRootExistence N)
    (p : Row (N+1) × positiveWeightSimplex (N+1)) :
    rowPolynomial (weightedRoot N hex p) = deletionPolynomial p.1 p.2.val := by
  apply Polynomial.ext
  exact congrFun (weightedRoot_coefficients N hex p)

/-- Evaluation pushforward of the actual DA link, with no distinctness premise. -/
theorem dixonAnderson_map_rowPolynomial_eval (θ : Theta) (n : ℕ) (b : Row (n+2)) (z : ℝ) :
    Measure.map (fun a : Row (n+1) => (rowPolynomial a).eval z)
      (OrbitalBeta.dixonAnderson θ n b) =
    Measure.map (fun w => (deletionPolynomial b w).eval z) (weightLaw (n+2) θ) := by
  change Measure.map _ (weightedRootKernel (n+1) (OrbitalBeta.weightedRootExistence (n+1)) θ b) = _
  rw [weightedRootKernel, samplingKernel_map _ _ _ _ (measurable_rowPolynomial_eval (n+1) z)]
  simp_rw [weightedRoot_polynomial]
  rw [← weightSimplexLaw_map (Nat.succ_pos (n+1)) θ,
    Measure.map_map (measurable_deletionPolynomial_eval b z) measurable_subtype_coe]
  rfl

theorem deletionPolynomial_eval_eq_prod_mul_weighted_inv {N : ℕ} (b : Row (N+1))
    (w : Fin (N+1) → ℝ) (z : ℝ) (hz : ∀ i, z ≠ b.val i) :
    (deletionPolynomial b w).eval z =
      (∏ i, (z-b.val i)) * ∑ j, w j / (z-b.val j) := by
  classical
  rw [deletionPolynomial_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : z-b.val j ≠ 0 := sub_ne_zero.mpr (hz j)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  field_simp

end OrbitalBeta.Foundations
