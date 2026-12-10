import ISDE.Finite.MatrixAffinePositive
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The deterministic restart identity of (87). The future multiplicative
path is inserted at the actual end of the past path. -/

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator NNReal

namespace ISDE.Finite

private theorem setIntegral_timeShift_nnreal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ≥0 → E) (hf : Continuous f) (s t : ℝ≥0) :
    (∫ r in Ioc (0:ℝ) ((s+t : ℝ≥0) : ℝ), f r.toNNReal) =
      (∫ r in Ioc (0:ℝ) (s:ℝ), f r.toNNReal) +
      ∫ r in Ioc (0:ℝ) (t:ℝ), f (s+r.toNNReal) := by
  let g (u : ℝ) := f u.toNNReal
  have hg : Continuous g := hf.comp continuous_real_toNNReal
  apply sub_eq_iff_eq_add'.mp
  calc
    _ = (∫ r in (0:ℝ)..((s+t : ℝ≥0) : ℝ), g r) -
        ∫ r in (0:ℝ)..(s:ℝ), g r := by
      rw [intervalIntegral.integral_of_le (s+t).coe_nonneg, intervalIntegral.integral_of_le s.coe_nonneg]
    _ = ∫ r in (s:ℝ)..((s+t : ℝ≥0) : ℝ), g r :=
      intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    _ = ∫ r in (0:ℝ)..(t:ℝ), g ((s:ℝ)+r) := by
      simpa only [zero_add, add_zero, NNReal.coe_add] using
        (intervalIntegral.integral_comp_add_left g (s:ℝ) (a := (0:ℝ)) (b := (t:ℝ))).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have he : ((s : ℝ)+r).toNNReal = s+r.toNNReal := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (add_nonneg s.coe_nonneg hr.1.le), NNReal.coe_add,
          Real.coe_toNNReal _ hr.1.le]
      exact congrArg f he

/-- The pathwise immigration integral splits into its past integral plus
the future integral conjugated by the common multiplicative endpoint. -/
theorem matrixImmigration_integral_restart {N : ℕ} (M U : ℝ≥0 → ComplexMatrix N)
    (hM : Continuous M) (hU : Continuous U) (s t : ℝ≥0)
    (hshift : ∀ r, M (s+r) = M s * U r) :
    let J := fun (A : ℝ≥0 → ComplexMatrix N) (T : ℝ≥0) =>
      (1 / 2 : ℝ) • ∫ r in Ioc (0:ℝ) (T:ℝ), A r.toNNReal * (A r.toNNReal)ᴴ
    J M (s+t) = J M s + M s * J U t * (M s)ᴴ := by
  let f (r : ℝ≥0) := M r * (M r)ᴴ
  let g (r : ℝ) := U r.toNNReal * (U r.toNNReal)ᴴ
  have hf : Continuous f := hM.mul hM.matrix_conjTranspose
  have hg : Continuous g := (hU.comp continuous_real_toNNReal).mul
    ((hU.comp continuous_real_toNNReal).matrix_conjTranspose)
  have hgi : IntegrableOn g (Ioc (0:ℝ) (t:ℝ)) := (hg.intervalIntegrable _ _).1
  let L : ComplexMatrix N →L[ℝ] ComplexMatrix N :=
    ((ContinuousLinearMap.mul ℝ (ComplexMatrix N)).flip (M s)ᴴ).comp
      (ContinuousLinearMap.mul ℝ (ComplexMatrix N) (M s))
  have he (r : ℝ) : f (s+r.toNNReal) = L (g r) := by
    change M (s+r.toNNReal) * (M (s+r.toNNReal))ᴴ =
      M s * (U r.toNNReal * (U r.toNNReal)ᴴ) * (M s)ᴴ
    rw [hshift, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  change (1 / 2 : ℝ) • (∫ r in Ioc (0:ℝ) ((s+t : ℝ≥0) : ℝ), f r.toNNReal) =
    (1 / 2 : ℝ) • (∫ r in Ioc (0:ℝ) (s:ℝ), f r.toNNReal) + M s * ((1 / 2 : ℝ) •
      (∫ r in Ioc (0:ℝ) (t:ℝ), g r)) * (M s)ᴴ
  rw [setIntegral_timeShift_nnreal f hf s t, smul_add]
  simp_rw [he]
  rw [L.integral_comp_comm hgi, ← map_smul]
  rfl

/-- The exact finite-horizon affine composition for (87). This algebraic
step is independent of the law of the Brownian restart. -/
theorem matrixAffineVariation_restart {N : ℕ} (M K U V : ℝ≥0 → ComplexMatrix N)
    (hM : Continuous M) (hU : Continuous U) (s t : ℝ≥0)
    (hshift : ∀ r, M (s+r) = M s * U r) (hK : K s * M s = 1)
    (hV : K (s+t) = V t * K s) (H : ComplexMatrix N) :
    let Φ := fun (A B : ℝ≥0 → ComplexMatrix N) (T : ℝ≥0) (X : ComplexMatrix N) =>
      B T * (X + (1 / 2 : ℝ) • ∫ r in Ioc (0:ℝ) (T:ℝ), A r.toNNReal * (A r.toNNReal)ᴴ) * (B T)ᴴ
    Φ M K (s+t) H = Φ U V t (Φ M K s H) := by
  let J := fun (A : ℝ≥0 → ComplexMatrix N) (T : ℝ≥0) =>
    (1 / 2 : ℝ) • ∫ r in Ioc (0:ℝ) (T:ℝ), A r.toNNReal * (A r.toNNReal)ᴴ
  change K (s+t) * (H + J M (s+t)) * (K (s+t))ᴴ =
    V t * (K s * (H + J M s) * (K s)ᴴ + J U t) * (V t)ᴴ
  have hJ := matrixImmigration_integral_restart M U hM hU s t hshift
  change J M (s+t) = J M s + M s * J U t * (M s)ᴴ at hJ
  rw [hJ, hV]
  have hstar : (M s)ᴴ * (K s)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hK]
    simp
  calc
    _ = V t * (K s * (H + J M s) * (K s)ᴴ +
        (K s * M s) * J U t * ((M s)ᴴ * (K s)ᴴ)) * (V t)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, mul_add, add_mul, add_assoc]
    _ = _ := by simp only [hK, hstar, one_mul, mul_one]

end ISDE.Finite
