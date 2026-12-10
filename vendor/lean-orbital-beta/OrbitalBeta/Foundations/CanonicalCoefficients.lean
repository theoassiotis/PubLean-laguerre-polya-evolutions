module

public import OrbitalBeta.Foundations.InfinityAlgebra
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
Low canonical-product coefficients from Assiotis–Najnudel arXiv:1905.08684v2,
Theorem 1.13, and their consequences for the deterministic rows.
-/
@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped BigOperators Topology
namespace OrbitalBeta.Foundations
open Draft

private def canonicalRootProduct (ω : Omega) (m : ℕ) : Polynomial ℝ :=
  ∏ k ∈ Finset.range m,
    ((1 - Polynomial.C (ω.alphaPlus k) * Polynomial.X) *
      (1 + Polynomial.C (ω.alphaMinus k) * Polynomial.X))

private theorem coeff_mul_two (p q : Polynomial ℝ) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 +
      p.coeff 2 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_range_succ, add_assoc]
  rfl

private theorem canonicalRootProduct_coeffs (ω : Omega) (m : ℕ) :
    (canonicalRootProduct ω m).coeff 0 = 1 ∧
    (canonicalRootProduct ω m).coeff 1 =
      (∑ k ∈ Finset.range m, ω.alphaMinus k) - ∑ k ∈ Finset.range m, ω.alphaPlus k ∧
    (canonicalRootProduct ω m).coeff 2 =
      (((∑ k ∈ Finset.range m, ω.alphaMinus k) - ∑ k ∈ Finset.range m, ω.alphaPlus k)^2 -
        (∑ k ∈ Finset.range m, (ω.alphaPlus k)^2) -
        (∑ k ∈ Finset.range m, (ω.alphaMinus k)^2)) / 2 := by
  induction m with
  | zero => simp [canonicalRootProduct, Polynomial.coeff_one]
  | succ m ih =>
      have hprod : canonicalRootProduct ω (m + 1) = canonicalRootProduct ω m *
          ((1 - Polynomial.C (ω.alphaPlus m) * Polynomial.X) *
            (1 + Polynomial.C (ω.alphaMinus m) * Polynomial.X)) := by
        simp only [canonicalRootProduct, Finset.prod_range_succ]
      rw [hprod]
      simp only [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one, coeff_mul_two,
        Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Nat.reduceEqDiff, ite_true, ite_false, mul_one, mul_zero, add_zero,
        zero_add, sub_zero, Finset.sum_range_succ, ih.1, ih.2.1, ih.2.2]
      constructor
      · norm_num
      constructor <;> ring

/-- The finite canonical product has constant coefficient one, at every cutoff. -/
theorem finiteGeneratingCoefficient_zero (ω : Omega) (m : ℕ) :
    finiteGeneratingCoefficient ω m 0 = 1 := by
  unfold finiteGeneratingCoefficient
  change ((_ : Polynomial ℝ) * canonicalRootProduct ω m).coeff 0 = 1
  rw [Polynomial.mul_coeff_zero, (canonicalRootProduct_coeffs ω m).1]
  norm_num [Finset.sum_range_succ]

/-- Centering cancels both first-order alpha sums at every finite cutoff. -/
theorem finiteGeneratingCoefficient_one (ω : Omega) (m : ℕ) :
    finiteGeneratingCoefficient ω m 1 = -ω.gamma1 := by
  unfold finiteGeneratingCoefficient
  change ((_ : Polynomial ℝ) * canonicalRootProduct ω m).coeff 1 = -ω.gamma1
  rw [Polynomial.mul_coeff_one, (canonicalRootProduct_coeffs ω m).1,
    (canonicalRootProduct_coeffs ω m).2.1]
  norm_num [Finset.sum_range_succ, pow_two, Polynomial.coeff_one, Polynomial.mul_coeff_one, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X]

/-- The second coefficient sees the Gaussian variance and finite alpha square sums. -/
theorem finiteGeneratingCoefficient_two (ω : Omega) (m : ℕ) :
    finiteGeneratingCoefficient ω m 2 =
      (ω.gamma1^2 - ω.gamma2 - (∑ k ∈ Finset.range m, (ω.alphaPlus k)^2) -
        (∑ k ∈ Finset.range m, (ω.alphaMinus k)^2)) / 2 := by
  unfold finiteGeneratingCoefficient
  change ((_ : Polynomial ℝ) * canonicalRootProduct ω m).coeff 2 = _
  rw [coeff_mul_two, (canonicalRootProduct_coeffs ω m).1,
    (canonicalRootProduct_coeffs ω m).2.1, (canonicalRootProduct_coeffs ω m).2.2]
  norm_num [Finset.sum_range_succ, pow_two, Polynomial.coeff_one, Polynomial.mul_coeff_one, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, coeff_mul_two]
  ring

/-- Constant coefficient convergence, without a hypothesis on the cutoff. -/
theorem tendsto_finiteGeneratingCoefficient_zero (ω : Omega) :
    Tendsto (fun m => finiteGeneratingCoefficient ω m 0) atTop (𝓝 1) := by
  simpa only [finiteGeneratingCoefficient_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))

/-- The first coefficient is already its limiting canonical value. -/
theorem tendsto_finiteGeneratingCoefficient_one (ω : Omega) :
    Tendsto (fun m => finiteGeneratingCoefficient ω m 1) atTop (𝓝 (-ω.gamma1)) := by
  simpa only [finiteGeneratingCoefficient_one] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => -ω.gamma1) atTop (𝓝 (-ω.gamma1)))

/-- Square summability gives the second coefficient's canonical limit. -/
theorem tendsto_finiteGeneratingCoefficient_two (ω : Omega) :
    Tendsto (fun m => finiteGeneratingCoefficient ω m 2) atTop
      (𝓝 ((ω.gamma1^2 - ω.delta) / 2)) := by
  have h : Tendsto (fun m =>
      (ω.gamma1^2 - ω.gamma2 - (∑ k ∈ Finset.range m, (ω.alphaPlus k)^2) -
        (∑ k ∈ Finset.range m, (ω.alphaMinus k)^2)) / 2) atTop
      (𝓝 ((ω.gamma1^2 - ω.gamma2 - (∑' k, (ω.alphaPlus k)^2) -
        (∑' k, (ω.alphaMinus k)^2)) / 2)) :=
    ((tendsto_const_nhds.sub ω.plus_sq_summable.tendsto_sum_tsum_nat).sub
      ω.minus_sq_summable.tendsto_sum_tsum_nat).div_const 2
  simpa only [finiteGeneratingCoefficient_two, Omega.delta, sub_add_eq_sub_sub] using h

/-- A coefficientwise limit necessarily has constant coefficient one. -/
theorem coefficientLimit_zero (ω : Omega) (c : ℕ → ℝ)
    (hc : ∀ j, Tendsto (fun m => finiteGeneratingCoefficient ω m j) atTop (𝓝 (c j))) :
    c 0 = 1 :=
  tendsto_nhds_unique (hc 0) (tendsto_finiteGeneratingCoefficient_zero ω)

/-- A coefficientwise limit necessarily has first coefficient `-gamma1`. -/
theorem coefficientLimit_one (ω : Omega) (c : ℕ → ℝ)
    (hc : ∀ j, Tendsto (fun m => finiteGeneratingCoefficient ω m j) atTop (𝓝 (c j))) :
    c 1 = -ω.gamma1 :=
  tendsto_nhds_unique (hc 1) (tendsto_finiteGeneratingCoefficient_one ω)

/-- A coefficientwise limit necessarily has second coefficient `(gamma1²-delta)/2`. -/
theorem coefficientLimit_two (ω : Omega) (c : ℕ → ℝ)
    (hc : ∀ j, Tendsto (fun m => finiteGeneratingCoefficient ω m j) atTop (𝓝 (c j))) :
    c 2 = (ω.gamma1^2 - ω.delta) / 2 :=
  tendsto_nhds_unique (hc 2) (tendsto_finiteGeneratingCoefficient_two ω)

/-- The canonical coefficient limit and shared row representation imply constant diagonals. -/
theorem diagonal_eq_gamma1_of_canonical_representation (ω : Omega) (a : Draft.Array)
    (c : ℕ → ℝ)
    (hc : ∀ j, Tendsto (fun m => finiteGeneratingCoefficient ω m j) atTop (𝓝 (c j)))
    (hrows : ∀ n, rowPolynomial (a n) = infinityRowPolynomial c (n + 1)) :
    ∀ n, diagonal a n = ω.gamma1 := by
  simpa only [coefficientLimit_one ω c hc, neg_neg] using
    diagonal_eq_neg_coeff_one_of_infinityRowPolynomial a c hrows

/-- Conditional packaging: the diagonal clause is derived from the canonical data.
This lemma assumes the array, its Dirac law, and its coefficient representation;
it does not construct or classify a deterministic boundary law. -/
theorem deterministicBoundary_of_canonical_representation (ω : Omega) (M : Law)
    (a : Draft.Array) (c : ℕ → ℝ)
    (hdirac : (M : Measure Draft.Array) = Measure.dirac a)
    (hc : ∀ j, Tendsto (fun m => finiteGeneratingCoefficient ω m j) atTop (𝓝 (c j)))
    (hrows : ∀ n, rowPolynomial (a n) = infinityRowPolynomial c (n + 1)) :
    DeterministicBoundary ω M :=
  ⟨a, c, hdirac, coefficientLimit_zero ω c hc, hc, hrows,
    diagonal_eq_gamma1_of_canonical_representation ω a c hc hrows⟩

end OrbitalBeta.Foundations
