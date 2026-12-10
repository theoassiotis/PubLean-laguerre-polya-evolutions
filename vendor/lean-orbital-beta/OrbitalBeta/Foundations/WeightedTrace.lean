module

public import OrbitalBeta.Boundary.DixonAnderson
public import OrbitalBeta.Foundations.InfinityAlgebra
public import OrbitalBeta.Foundations.OVStatistics

/-! The weighted trace identity for a single deletion step, including ties. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

lemma coeff_deletionPolynomial_pred {N : ℕ} (hN : 0 < N)
    (b : Row (N+1)) (w : Fin (N+1) → ℝ) :
    (deletionPolynomial b w).coeff (N-1) =
      -∑ j, w j * (rowSum b - b.val j) := by
  classical
  unfold deletionPolynomial
  rw [Polynomial.finsetSum_coeff]
  have hp (j : Fin (N+1)) :
      (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b.val k))).coeff (N-1) =
        -(rowSum b - b.val j) := by
    have hc : (Finset.univ.erase j : Finset (Fin (N+1))).card = N := by simp
    have hs : 0 < (Finset.univ.erase j : Finset (Fin (N+1))).card := by simpa [hc] using hN
    have h := Polynomial.prod_X_sub_C_coeff_card_pred
      (Finset.univ.erase j) b.val hs
    rw [hc] at h
    rw [h]
    congr 1
    rw [Finset.sum_erase_eq_sub (f := b.val) (Finset.mem_univ j)]
    rfl
  simp_rw [Polynomial.coeff_C_mul, hp, mul_neg]
  rw [Finset.sum_neg_distrib]

/-- The lost trace is the weighted upper entry, with no distinctness assumption. -/
theorem rowSum_sub_eq_weighted_trace {N : ℕ} (b : Row (N+1)) (a : Row N)
    (w : Fin (N+1) → ℝ) (hsum : ∑ j, w j = 1)
    (hc : rowCoefficients a = deletionCoefficients b w) :
    rowSum b - rowSum a = ∑ j, w j * b.val j := by
  classical
  by_cases hN : 0 < N
  · have h := congrFun hc (N-1)
    change (rowPolynomial a).coeff (N-1) = (deletionPolynomial b w).coeff (N-1) at h
    rw [coeff_rowPolynomial_pred hN, coeff_deletionPolynomial_pred hN] at h
    have hs : ∑ j, w j * (rowSum b - b.val j) =
        rowSum b - ∑ j, w j * b.val j := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    rw [hs] at h
    linarith
  · have hz : N = 0 := by omega
    subst N
    have hw : w 0 = 1 := by simpa using hsum
    simp [rowSum, hw]

theorem weightedRoot_trace (N : ℕ) (hex : WeightedRootExistence N)
    (p : Row (N+1) × positiveWeightSimplex (N+1)) :
    rowSum p.1 - rowSum (weightedRoot N hex p) = ∑ j, p.2.val j * p.1.val j :=
  rowSum_sub_eq_weighted_trace p.1 (weightedRoot N hex p) p.2.val
    p.2.property.2 (weightedRoot_coefficients N hex p)

/-- The one-step diagonal law is the convex weighted trace of the upper row. -/
theorem weightedRootKernel_map_trace (N : ℕ) (hex : WeightedRootExistence N)
    (θ : Theta) (b : Row (N+1)) :
    Measure.map (fun a => rowSum b - rowSum a) (weightedRootKernel N hex θ b) =
      Measure.map (fun w => ∑ j, w j * b.val j) (weightLaw (N+1) θ) := by
  have hm : Measurable (fun a : Row N => rowSum b - rowSum a) :=
    measurable_const.sub (measurable_rowSum N)
  have hw : Measurable (fun w : Fin (N+1) → ℝ => ∑ j, w j * b.val j) :=
    Finset.measurable_fun_sum Finset.univ fun j _ => (measurable_pi_apply j).mul_const _
  rw [weightedRootKernel, samplingKernel_map _ _ _ _ hm]
  have he : (fun w : positiveWeightSimplex (N+1) =>
      rowSum b - rowSum (weightedRoot N hex (b,w))) =
      (fun w : positiveWeightSimplex (N+1) => ∑ j, w.val j * b.val j) :=
    funext fun w => weightedRoot_trace N hex (b,w)
  rw [he]
  rw [← weightSimplexLaw_map (Nat.succ_pos N) θ,
    Measure.map_map hw measurable_subtype_coe]
  rfl

theorem dixonAnderson_map_trace (θ : Theta) (n : ℕ) (b : Row (n+2)) :
    Measure.map (fun a => rowSum b - rowSum a) (OrbitalBeta.dixonAnderson θ n b) =
      Measure.map (fun w => ∑ j, w j * b.val j) (weightLaw (n+2) θ) :=
  weightedRootKernel_map_trace (n+1) (OrbitalBeta.weightedRootExistence (n+1)) θ b

end OrbitalBeta.Foundations
