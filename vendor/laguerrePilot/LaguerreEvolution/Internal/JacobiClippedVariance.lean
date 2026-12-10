module

public import LaguerreEvolution.Internal.JacobiDiffusionRegularity
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Literal globally Lipschitz clipping and nonnegative Jacobi variance.
The clipped square root agrees with the actual source diffusion everywhere. -/

@[expose] public section

open Set
open scoped NNReal

namespace LaguerreGeneral.Internal

noncomputable def jacobiUnitClip (x : ℝ) : ℝ := max 0 (min 1 x)

lemma jacobiUnitClip_range (x : ℝ) : jacobiUnitClip x ∈ Icc (0 : ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma jacobiUnitClip_eq_on_cube (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : jacobiUnitClip x = x := by
  simp only [jacobiUnitClip, min_eq_right hx.2, max_eq_right hx.1]

lemma jacobiUnitClip_lipschitz : LipschitzWith 1 jacobiUnitClip := by
  exact (LipschitzWith.id.const_min (1 : ℝ)).const_max 0

lemma jacobiUnitClip_zero_of_nonpos (x : ℝ) (hx : x ≤ 0) : jacobiUnitClip x = 0 :=
  max_eq_left ((min_le_right (1 : ℝ) x).trans hx)

lemma jacobiUnitClip_one_of_one_le (x : ℝ) (hx : 1 ≤ x) : jacobiUnitClip x = 1 := by
  simp only [jacobiUnitClip, min_eq_left hx, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

noncomputable def jacobiClippedVariance (x : ℝ) : ℝ := jacobiUnitClip x * (1 - jacobiUnitClip x)

lemma jacobiClippedVariance_range (x : ℝ) : jacobiClippedVariance x ∈ Icc (0 : ℝ) (1 / 4) := by
  have hx := jacobiUnitClip_range x
  constructor
  · exact mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  · dsimp only [jacobiClippedVariance]
    nlinarith only [sq_nonneg (2 * jacobiUnitClip x - 1)]

lemma jacobiClippedVariance_eq_on_cube (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    jacobiClippedVariance x = x * (1 - x) := by
  rw [jacobiClippedVariance, jacobiUnitClip_eq_on_cube x hx]

lemma jacobiClippedVariance_lipschitz : LipschitzWith 1 jacobiClippedVariance := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hq := jacobi_variance_abs_sub_le (jacobiUnitClip x) (jacobiUnitClip y)
    (jacobiUnitClip_range x) (jacobiUnitClip_range y)
  have hc := jacobiUnitClip_lipschitz.dist_le_mul x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, jacobiClippedVariance] using hq.trans hc

lemma jacobiClippedVariance_zero_outside (x : ℝ) (hx : x ≤ 0 ∨ 1 ≤ x) :
    jacobiClippedVariance x = 0 := by
  rcases hx with hx | hx
  · simp only [jacobiClippedVariance, jacobiUnitClip_zero_of_nonpos x hx, zero_mul]
  · simp only [jacobiClippedVariance, jacobiUnitClip_one_of_one_le x hx, sub_self, mul_zero]

lemma jacobiClippedVariance_eq_max (x : ℝ) :
    jacobiClippedVariance x = max 0 (x * (1 - x)) := by
  by_cases hx0 : x ≤ 0
  · rw [jacobiClippedVariance_zero_outside x (Or.inl hx0),
      max_eq_left (mul_nonpos_of_nonpos_of_nonneg hx0 (by linarith))]
  · by_cases hx1 : 1 ≤ x
    · rw [jacobiClippedVariance_zero_outside x (Or.inr hx1),
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hx1))]
    · have hx : x ∈ Icc (0 : ℝ) 1 := ⟨(lt_of_not_ge hx0).le, (lt_of_not_ge hx1).le⟩
      rw [jacobiClippedVariance_eq_on_cube x hx,
        max_eq_right (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]

lemma jacobiItoDiffusion_eq_clipped (x : ℝ) :
    jacobiItoDiffusion x = 2 * Real.sqrt (jacobiClippedVariance x) := by
  have hs : Real.sqrt (x * (1 - x)) ^ 2 = jacobiClippedVariance x := by
    rw [Real.sq_sqrt', max_comm, ← jacobiClippedVariance_eq_max x]
  have hv := Real.sq_sqrt (jacobiClippedVariance_range x).1
  have he : Real.sqrt (x * (1 - x)) = Real.sqrt (jacobiClippedVariance x) :=
    (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp (hs.trans hv.symm)
  exact congrArg (fun r : ℝ => 2 * r) he

end LaguerreGeneral.Internal
