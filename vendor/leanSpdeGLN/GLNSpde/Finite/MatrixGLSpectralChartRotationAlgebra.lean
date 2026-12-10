module

public import GLNSpde.Finite.MatrixGLSpectralChartNoise

/-! Finite algebra shared by actual spectral stochastic rotations. -/

@[expose] public section

open scoped BigOperators

namespace GLNSpde.SpectralChartRotation

/-- Exact finite projections of orthonormal real coefficient rows have the
Euclidean squared norm. The driver and output index types may differ. -/
theorem projection_energy {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (K : ι → α → ℝ) (hK : ∀ i j, (∑ a, K i a * K j a) = if i=j then 1 else 0) (η : ι → ℝ) :
    (∑ a, (∑ i, η i * K i a)^2) = ∑ i, (η i)^2 := by
  calc
    _ = ∑ a, ∑ i, ∑ j, η i * η j * (K i a * K j a) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, η i * η j * (∑ a, K i a * K j a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    _ = _ := by simp_rw [hK]; simp [mul_ite, pow_two]

/-- Every entry in an orthonormal real coefficient row is bounded by one. -/
theorem coefficient_bound {ι α : Type*} [Fintype α] [DecidableEq ι]
    (K : ι → α → ℝ) (hK : ∀ i j, (∑ a, K i a * K j a) = if i=j then 1 else 0)
    (i : ι) (a : α) : |K i a| ≤ 1 := by
  classical
  have hh := hK i i
  simp only [ite_true, ← pow_two] at hh
  have hsq : (K i a)^2 ≤ 1 := by
    rw [← hh]
    exact Finset.single_le_sum (fun b _ => sq_nonneg (K i b)) (Finset.mem_univ a)
  nlinarith [sq_abs (K i a),abs_nonneg (K i a)]

/-- A finite projection is uniformly bounded by the l1 coefficient sum. -/
theorem projection_bound {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (K : ι → α → ℝ) (hK : ∀ i j, (∑ a, K i a * K j a) = if i=j then 1 else 0)
    (η : ι → ℝ) (a : α) : |∑ i, η i * K i a| ≤ ∑ i, |η i| := by
  calc
    _ ≤ ∑ i, |η i * K i a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (coefficient_bound K hK i a) (abs_nonneg (η i))

end GLNSpde.SpectralChartRotation
