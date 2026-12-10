module

public import OrbitalBeta.Foundations.DunklDividedDifferenceIntegral
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! The existing swap segment as a genuine complex continuous linear map,
with its exact contraction and parameter-continuity properties. -/
@[expose] public section
noncomputable section
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The actual coordinate transposition as a continuous linear map. -/
def swapCoordinatesLinear (i j : σ) : (σ → ℂ) →L[ℂ] (σ → ℂ) :=
  ContinuousLinearMap.pi (fun k => ContinuousLinearMap.proj (Equiv.swap i j k))

omit [Fintype σ] in
@[simp] theorem swapCoordinatesLinear_apply (i j : σ) (z : σ → ℂ) :
    swapCoordinatesLinear i j z = swapComplexCoordinates i j z := rfl

/-- Convex interpolation between the coordinate transposition and identity. -/
def swapSegmentLinear (i j : σ) (t : ℝ) : (σ → ℂ) →L[ℂ] (σ → ℂ) :=
  (1-(t : ℂ)) • swapCoordinatesLinear i j +
    (t : ℂ) • ContinuousLinearMap.id ℂ (σ → ℂ)

omit [Fintype σ] in
@[simp] theorem swapSegmentLinear_apply (i j : σ) (t : ℝ) (z : σ → ℂ) :
    swapSegmentLinear i j t z = swapSegment i j z t := by
  ext k
  simp only [swapSegmentLinear, add_apply, smul_apply, smul_eq_mul,
    swapCoordinatesLinear_apply, ContinuousLinearMap.id_apply,
    swapSegment, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
  ring

/-- The operator-valued interpolation is continuous for every real parameter. -/
theorem continuous_swapSegmentLinear (i j : σ) :
    Continuous (swapSegmentLinear i j : ℝ → (σ → ℂ) →L[ℂ] (σ → ℂ)) := by
  exact ((continuous_const.sub Complex.continuous_ofReal).smul continuous_const).add
    (Complex.continuous_ofReal.smul continuous_const)

/-- The root direction has supremum norm at most one, also when i=j. -/
theorem norm_swapRootDirection_le (i j : σ) :
    ‖(Pi.single i 1-Pi.single j 1 : σ → ℂ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  simp only [Pi.sub_apply, Pi.single_apply]
  split_ifs <;> norm_num

/-- The actual swap interpolation is a contraction in the supremum norm. -/
theorem norm_swapSegmentLinear_le (i j : σ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖swapSegmentLinear i j t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro k
  change ‖(1-(t : ℂ))*z (Equiv.swap i j k)+(t : ℂ)*z k‖ ≤ ‖z‖
  have h₁ : ‖(1-(t : ℂ))‖ = 1-t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have h₂ : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc
    _ ≤ ‖(1-(t : ℂ))*z (Equiv.swap i j k)‖+‖(t : ℂ)*z k‖ := norm_add_le _ _
    _ = (1-t)*‖z (Equiv.swap i j k)‖+t*‖z k‖ := by rw [norm_mul, norm_mul, h₁, h₂]
    _ ≤ (1-t)*‖z‖+t*‖z‖ := add_le_add
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm z _) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm z _) ht.1)
    _ = ‖z‖ := by ring

end OrbitalBeta.Foundations
