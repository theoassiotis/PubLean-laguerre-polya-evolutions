module

public import OrbitalBeta.Foundations.RowPolynomial
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
Algebra for the deterministic infinite-parameter links, following §§1–2 of
Assiotis–Najnudel, arXiv:1905.08684v2. All product identities allow repeated roots.
-/
@[expose] public section
noncomputable section

open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- Uniform deletion weights give the normalized derivative, including at tied roots.
The identity is also valid at level zero with the usual field convention `1 / 0 = 0`. -/
theorem deletionPolynomial_uniform_eq_derivative {N : ℕ} (b : Row N) :
    deletionPolynomial b (fun _ => 1 / (N : ℝ)) =
      Polynomial.C (1 / (N : ℝ)) * (rowPolynomial b).derivative := by
  classical
  simp only [deletionPolynomial, rowPolynomial, Polynomial.derivative_prod_finset,
    Polynomial.derivative_X_sub_C, mul_one, Finset.mul_sum]

/-- The penultimate coefficient is the negative row sum; no strict ordering is used. -/
theorem coeff_rowPolynomial_pred {N : ℕ} (hN : 0 < N) (b : Row N) :
    (rowPolynomial b).coeff (N - 1) = -rowSum b := by
  simpa only [rowPolynomial, rowSum, Finset.card_univ, Fintype.card_fin] using
    Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin N)) b.val
      (by simpa using hN)

/-- The shared coefficient sequence fixes the first lower coefficient at every level. -/
theorem coeff_infinityRowPolynomial_pred (c : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    (infinityRowPolynomial c N).coeff (N - 1) = (N : ℝ) * c 1 := by
  have hpred : N - 1 ≠ N := by omega
  have hfac : (Nat.factorial N : ℝ) = (N : ℝ) * (Nat.factorial (N - 1) : ℝ) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    simp [Nat.factorial_succ, Nat.cast_mul]
  have hfacne : (Nat.factorial (N - 1) : ℝ) ≠ 0 := by positivity
  simp only [infinityRowPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right hpred, zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp only [zero_add, ite_true]
    rw [hfac]
    field_simp
  · intro j hj hj0
    have hjN : j < N := Finset.mem_range.mp hj
    have hne : N - 1 ≠ N - (j + 1) := by omega
    simp [hne]
  · intro h
    exact (h (Finset.mem_range.mpr hN)).elim

/-- An exact shared-coefficient representation determines the sum of a row. -/
theorem rowSum_eq_neg_mul_of_infinityRowPolynomial {N : ℕ} (hN : 0 < N)
    (b : Row N) (c : ℕ → ℝ)
    (hb : rowPolynomial b = infinityRowPolynomial c N) :
    rowSum b = -(N : ℝ) * c 1 := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff (N - 1)) hb
  rw [coeff_rowPolynomial_pred hN, coeff_infinityRowPolynomial_pred c hN] at h
  linarith

/-- Every diagonal entry equals `-c 1` if all rows use the same coefficient sequence. -/
theorem diagonal_eq_neg_coeff_one_of_infinityRowPolynomial (a : Draft.Array)
    (c : ℕ → ℝ)
    (hrows : ∀ n, rowPolynomial (a n) = infinityRowPolynomial c (n + 1)) :
    ∀ n, diagonal a n = -c 1 := by
  intro n
  cases n with
  | zero =>
      rw [diagonal, rowSum_eq_neg_mul_of_infinityRowPolynomial (by omega) (a 0) c (hrows 0)]
      norm_num
  | succ n =>
      rw [diagonal,
        rowSum_eq_neg_mul_of_infinityRowPolynomial (by omega) (a (n+1)) c (hrows (n+1)),
        rowSum_eq_neg_mul_of_infinityRowPolynomial (by omega) (a n) c (hrows n)]
      push_cast
      ring

/-- The deterministic family is consistent under differentiation at every level. -/
theorem derivative_infinityRowPolynomial_succ (c : ℕ → ℝ) (N : ℕ) :
    (infinityRowPolynomial c (N + 1)).derivative =
      Polynomial.C ((N + 1 : ℕ) : ℝ) * infinityRowPolynomial c N := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range N) :
      (Polynomial.C (c (j + 1) * (Nat.factorial (N + 1) : ℝ) /
          (Nat.factorial (N + 1 - (j + 1)) : ℝ)) *
        Polynomial.X ^ (N + 1 - (j + 1))).derivative =
      Polynomial.C ((N + 1 : ℕ) : ℝ) *
        (Polynomial.C (c (j + 1) * (Nat.factorial N : ℝ) /
          (Nat.factorial (N - (j + 1)) : ℝ)) *
        Polynomial.X ^ (N - (j + 1))) := by
    have hjN := Finset.mem_range.mp hj
    have hdiff : N + 1 - (j + 1) = (N - (j + 1)) + 1 := by omega
    rw [Polynomial.derivative_C_mul_X_pow, hdiff, Nat.add_sub_cancel,
      ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hq : ((N - (j + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hfq : (Nat.factorial (N - (j + 1)) : ℝ) ≠ 0 := by positivity
    field_simp
  unfold infinityRowPolynomial
  rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_sum,
    Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
    Polynomial.derivative_C, add_zero]
  rw [mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl hterm

/-- Positive-level normalization matches the equal-weight deletion kernel. -/
theorem normalized_derivative_infinityRowPolynomial (c : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    Polynomial.C (1 / (N : ℝ)) * (infinityRowPolynomial c N).derivative =
      infinityRowPolynomial c (N - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [derivative_infinityRowPolynomial_succ, ← mul_assoc, ← Polynomial.C_mul]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hn, Polynomial.C_1, one_mul]
  rfl

/-- Equal-weight deletion sends one member of the deterministic family to the preceding one. -/
theorem deletionPolynomial_eq_infinityRowPolynomial (c : ℕ → ℝ) (N : ℕ)
    (b : Row (N + 1)) (hb : rowPolynomial b = infinityRowPolynomial c (N + 1)) :
    deletionPolynomial b (fun _ => 1 / ((N + 1 : ℕ) : ℝ)) =
      infinityRowPolynomial c N := by
  rw [deletionPolynomial_uniform_eq_derivative, hb,
    normalized_derivative_infinityRowPolynomial c (by omega)]
  rfl

end OrbitalBeta.Foundations
