module

public import GLNSpde.Finite.LogDoobDensity
public import InterlacingDiffusions.Analysis.BrownianIntertwining

/-! The determinant calculation for Proposition 2.3 in increasing log
coordinates. The geometric rank shift reduces the two fibre integrals to
the checked Gaussian CDF determinant calculation. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InterlacingDiffusions Set
open scoped BigOperators NNReal

namespace GLNSpde

/-- The lognormal Jacobian in (24) leaves a Gaussian with rank-dependent
drift. -/
def glLogGaussian (θ : ℝ) (n : ℕ) (t : ℝ≥0) (a b : ℝ) : ℝ :=
  gaussianPDFReal (a + glLogDrift θ n * t) t b

private theorem glLogGaussian_rank_shift (θ : ℝ) (n : ℕ) {t : ℝ≥0} (ht : t ≠ 0) (a b : ℝ) :
    Real.exp a * glLogGaussian θ n t a b =
      Real.exp (b - (θ / 2 - n) * t) * glLogGaussian θ (n + 1) t a b := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht : 0 < t)
  simp only [glLogGaussian, ← glLognormalDensity_exp]
  have he : Real.exp (b - (θ / 2 - n) * (t : ℝ)) =
      Real.exp b * Real.exp (-(θ / 2 - n) * (t : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [glLognormalDensity_rank_shift θ n ht' (Real.exp_pos a) (Real.exp_pos b), he]
  field_simp [Real.exp_ne_zero]

private theorem integral_Icc_translate (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ u in Icc a b, f (u + c)) = ∫ u in Icc (a + c) (b + c), f u := by
  have hbc : a + c ≤ b + c := by linarith
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc]
  exact intervalIntegral.integral_comp_add_right f c

private theorem integrable_glWeightedGaussian (θ : ℝ) (n : ℕ) {t : ℝ≥0} (ht : t ≠ 0)
    (b : ℝ) : Integrable (fun a => Real.exp a * glLogGaussian θ n t a b) := by
  simp_rw [glLogGaussian_rank_shift θ n ht]
  apply Integrable.const_mul
  simp only [glLogGaussian, gaussianPDFReal_comm t _ b]
  exact (integrable_gaussianPDFReal b t).comp_add_right _

private theorem integral_det_weightedFibre (θ : ℝ) {n : ℕ} {t : ℝ≥0} (ht : t ≠ 0)
    (x : Fin (n + 1) → ℝ) (z : Fin n → ℝ) :
    (∫ y : Fin n → ℝ in fibre x,
      determinantKernel (fun a b => Real.exp a * glLogGaussian θ n t a b) y z) =
      (Matrix.of (fun i j : Fin n =>
        ∫ u in Icc (lower x i) (upper x i), Real.exp u * glLogGaussian θ n t u (z j))).det := by
  unfold fibre determinantKernel
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integral_det_rows_pi
    (fun i : Fin n => volume.restrict (Icc (lower x i) (upper x i)))
    (fun _ j u => Real.exp u * glLogGaussian θ n t u (z j))
    (fun _ j => (integrable_glWeightedGaussian θ n ht (z j)).integrableOn)

private theorem integral_det_weightedFibre_translate (θ : ℝ) {n : ℕ}
    {t : ℝ≥0} (ht : t ≠ 0) (x : Fin (n + 1) → ℝ) (z : Fin n → ℝ)
    (hx : Monotone x) :
    (∫ y : Fin n → ℝ in fibre x,
      determinantKernel (fun a b => Real.exp a * glLogGaussian θ n t a b) y z) =
      Real.exp ((∑ j, z j) - n * ((θ / 2 - n) * t)) *
      ∫ y : Fin n → ℝ in fibre (fun i => x i + glLogDrift θ (n + 1) * t),
        determinantKernel (fun a b => gaussianPDFReal a t b) y z := by
  rw [integral_det_weightedFibre θ ht, integral_gaussian_fibre_eq_det]
  let c := glLogDrift θ (n + 1) * (t : ℝ)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j =>
    ∫ u in Icc (lower (fun i => x i + c) i) (upper (fun i => x i + c) i),
      gaussianPDFReal u t (z j))
  let v (j : Fin n) := Real.exp (z j - (θ / 2 - n) * t)
  have hm : (Matrix.of (fun i j : Fin n =>
        ∫ u in Icc (lower x i) (upper x i), Real.exp u * glLogGaussian θ n t u (z j))) =
      Matrix.of (fun i j => v j * A i j) := by
    ext i j
    simp only [Matrix.of_apply, v, A]
    simp_rw [glLogGaussian_rank_shift θ n ht]
    rw [integral_const_mul]
    simp only [glLogGaussian]
    exact congrArg (fun r : ℝ => v j * r)
      (integral_Icc_translate (fun u => gaussianPDFReal u t (z j)) (lower_le_upper hx i) c)
  rw [hm, Matrix.det_mul_row]
  simp_rw [v, ← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rfl

/-- The exact determinant balance behind (27), including the Jacobian of
the lower-level link and the compensation of the rank shift by the
difference of consecutive Vandermonde eigenvalues. -/
theorem glLogGaussian_intertwining_integrals (θ : ℝ) {n : ℕ} {t : ℝ≥0} (ht : t ≠ 0)
    (x : Fin (n + 1) → ℝ) (z : Fin n → ℝ) (hx : StrictMono x) (hz : StrictMono z) :
    Real.exp (-glVandermondeRate θ n * t) *
      (∫ y : Fin n → ℝ in fibre x,
        Real.exp (∑ i, y i) * determinantKernel (glLogGaussian θ n t) y z) =
    Real.exp (-glVandermondeRate θ (n + 1) * t + ∑ j, z j) *
      ∫ y : Fin (n + 1) → ℝ in inverseFibre z,
        determinantKernel (glLogGaussian θ (n + 1) t) x y := by
  have hf (y : Fin n → ℝ) : Real.exp (∑ i, y i) *
      determinantKernel (glLogGaussian θ n t) y z =
      determinantKernel (fun a b => Real.exp a * glLogGaussian θ n t a b) y z := by
    unfold determinantKernel
    rw [Real.exp_sum]
    exact (Matrix.det_mul_column (fun i => Real.exp (y i))
      (Matrix.of (fun i j => glLogGaussian θ n t (y i) (z j)))).symm
  simp_rw [hf, integral_det_weightedFibre_translate θ ht x z hx.monotone]
  let x' (i : Fin (n + 1)) := x i + glLogDrift θ (n + 1) * (t : ℝ)
  have hx' : StrictMono x' := fun _ _ hij => add_lt_add_left (hx hij) _
  rw [integral_gaussian_interlacing x' z ht hx' hz, ← mul_assoc, ← Real.exp_add]
  have hrate := congrArg (fun r : ℝ => r * (t : ℝ)) (glVandermondeRate_succ_sub θ n)
  congr 2
  linarith only [hrate]

end GLNSpde
