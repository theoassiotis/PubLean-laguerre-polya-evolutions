module

public import InterlacingDiffusions.Basic

/-! Vandermonde averages under independent identically distributed increments.
This is an unrestricted product-measure identity and does not identify a killed
transition kernel or prove an optional-stopping assertion. -/

@[expose] public section

noncomputable section

open MeasureTheory Finset

namespace InterlacingDiffusions

private theorem iid_det_rows_expansion {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Integrable coordinate rows give an integrable determinant on the actual
finite product measure. -/
theorem integrable_det_rows_pi {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → Fin n → ℝ → ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ i)) :
    Integrable (fun y : Fin n → ℝ => (Matrix.of (fun i j => f i j (y i))).det)
      (Measure.pi μ) := by
  simp_rw [iid_det_rows_expansion, Matrix.of_apply]
  apply integrable_finsetSum
  intro σ hσ
  exact (Integrable.fintype_prod (fun i => hf i (σ i))).const_mul _

set_option backward.isDefEq.respectTransparency false in
/-- Integrate independent determinant rows against their actual product measure. -/
theorem integral_det_rows_pi {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → Fin n → ℝ → ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ i)) :
    (∫ y : Fin n → ℝ, (Matrix.of (fun i j => f i j (y i))).det ∂Measure.pi μ) =
      (Matrix.of (fun i j => ∫ t, f i j t ∂μ i)).det := by
  simp_rw [iid_det_rows_expansion, Matrix.of_apply]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_fintype_prod_eq_prod]
  · intro σ hσ
    exact (Integrable.fintype_prod (fun i => hf i (σ i))).const_mul _

/-- Arbitrary common lower-order monomial corrections do not change the
Vandermonde determinant. Here they are expressed in binomial moment form. -/
theorem det_binomialMoments {n : ℕ} (x : Fin n → ℝ) (m : ℕ → ℝ) (hm : m 0 = 1) :
    (Matrix.of (fun i j : Fin n =>
      ∑ k ∈ Finset.range (j.val + 1),
        (j.val.choose k : ℝ) * m (j.val - k) * x i ^ k)).det = vandermonde x := by
  let U : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun i j => (j.val.choose i.val : ℝ) * m (j.val - i.val))
  have hU : U.IsUpperTriangular := by
    intro i j hij
    dsimp [U]
    rw [Nat.choose_eq_zero_of_lt (show j.val < i.val from hij)]
    simp
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    simp [U, hm]
  have hfactor :
      Matrix.of (fun i j : Fin n => ∑ k ∈ Finset.range (j.val + 1),
        (j.val.choose k : ℝ) * m (j.val - k) * x i ^ k) = Matrix.vandermonde x * U := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, U]
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ => x i ^ k * ((j.val.choose k : ℝ) * m (j.val - k))) n]
    calc
      _ = ∑ k ∈ Finset.range n, (j.val.choose k : ℝ) * m (j.val - k) * x i ^ k := by
        apply Finset.sum_subset (Finset.range_mono j.isLt)
        intro k hk hkj
        have hjk : j.val < k := by
          simp only [Finset.mem_range, not_lt] at hkj
          omega
        rw [Nat.choose_eq_zero_of_lt hjk]
        simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
  rw [hfactor, Matrix.det_mul, hdetU, mul_one]
  rfl

/-- Finite moments through an exponent imply integrability of a translated power. -/
theorem integrable_shift_pow (μ : Measure ℝ) (a : ℝ) (j : ℕ)
    (hmom : ∀ k ≤ j, Integrable (fun t : ℝ => t ^ k) μ) :
    Integrable (fun t : ℝ => (a + t) ^ j) μ := by
  simp_rw [add_pow]
  apply integrable_finsetSum
  intro k hk
  exact ((hmom (j - k) (Nat.sub_le j k)).const_mul (a ^ k)).mul_const (j.choose k : ℝ)

/-- Binomial formula for a translated moment, using actual real integrals. -/
theorem integral_shift_pow (μ : Measure ℝ) (a : ℝ) (j : ℕ)
    (hmom : ∀ k ≤ j, Integrable (fun t : ℝ => t ^ k) μ) :
    (∫ t, (a + t) ^ j ∂μ) =
      ∑ k ∈ Finset.range (j + 1),
        (j.choose k : ℝ) * (∫ t, t ^ (j - k) ∂μ) * a ^ k := by
  simp_rw [add_pow]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [integral_mul_const, integral_const_mul]
    ring
  · intro k hk
    exact ((hmom (j - k) (Nat.sub_le j k)).const_mul (a ^ k)).mul_const (j.choose k : ℝ)

/-- Shifted moments of a common probability measure form monic columns,
whose determinant is the original Vandermonde. -/
theorem det_integral_shift_powers {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : Fin n → ℝ) (hmom : ∀ k ≤ n, Integrable (fun t : ℝ => t ^ k) μ) :
    (Matrix.of (fun i j : Fin n => ∫ t, (x i + t) ^ j.val ∂μ)).det =
      vandermonde x := by
  have hmatrix : Matrix.of (fun i j : Fin n => ∫ t, (x i + t) ^ j.val ∂μ) =
      Matrix.of (fun i j : Fin n => ∑ k ∈ Finset.range (j.val + 1),
        (j.val.choose k : ℝ) * (∫ t, t ^ (j.val - k) ∂μ) * x i ^ k) := by
    ext i j
    exact integral_shift_pow μ (x i) j.val
      (fun k hk => hmom k (hk.trans (Nat.le_of_lt j.isLt)))
  rw [hmatrix]
  exact det_binomialMoments x (fun k => ∫ t : ℝ, t ^ k ∂μ) (by simp)

/-- Sufficient finite moments imply actual integrability of the Vandermonde
under independent common increments. -/
theorem integrable_vandermonde_iid {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : Fin n → ℝ) (hmom : ∀ k ≤ n, Integrable (fun t : ℝ => t ^ k) μ) :
    Integrable (fun y : Fin n → ℝ => vandermonde (fun i => x i + y i))
      (Measure.pi (fun _ : Fin n => μ)) := by
  exact integrable_det_rows_pi (fun _ : Fin n => μ)
    (fun i j t => (x i + t) ^ j.val)
    (fun i j => integrable_shift_pow μ (x i) j.val
      (fun k hk => hmom k (hk.trans (Nat.le_of_lt j.isLt))))

/-- The Vandermonde has unchanged expectation under independent identically
distributed increments with sufficient finite moments. This statement concerns
the unrestricted product law; no chamber killing or stopping is asserted. -/
theorem integral_vandermonde_iid {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : Fin n → ℝ) (hmom : ∀ k ≤ n, Integrable (fun t : ℝ => t ^ k) μ) :
    (∫ y : Fin n → ℝ, vandermonde (fun i => x i + y i)
      ∂Measure.pi (fun _ : Fin n => μ)) = vandermonde x := by
  calc
    _ = (Matrix.of (fun i j : Fin n => ∫ t, (x i + t) ^ j.val ∂μ)).det :=
      integral_det_rows_pi (fun _ : Fin n => μ) (fun i j t => (x i + t) ^ j.val)
        (fun i j => integrable_shift_pow μ (x i) j.val
          (fun k hk => hmom k (hk.trans (Nat.le_of_lt j.isLt))))
    _ = vandermonde x := det_integral_shift_powers μ x hmom

end InterlacingDiffusions
