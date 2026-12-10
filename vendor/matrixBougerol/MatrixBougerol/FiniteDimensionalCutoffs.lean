module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-!
# Literal finite-dimensional coefficient cutoffs

These standard auxiliary coefficients agree with the original coefficients
on the indicated closed sup-norm balls. They are not substitute definitions
for the paper's SDE, nor do these deterministic estimates prove exit-time
consistency, nonexplosion, or a glued stochastic solution.
-/

@[expose] public section

open scoped NNReal

namespace MatrixBougerol.FiniteDimensionalCutoffs

/-- Clip each real coordinate to the closed interval `[-R,R]`. -/
def coordinateClip {n : ℕ} (R : ℝ≥0) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => max (-(R : ℝ)) (min (R : ℝ) (z i))

theorem lipschitzWith_coordinateClip (n : ℕ) (R : ℝ≥0) :
    LipschitzWith 1 (@coordinateClip n R) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have hi := (((LipschitzWith.eval (α := fun _ : Fin n => ℝ) i).const_min (R : ℝ)).const_max
    (-(R : ℝ))).dist_le_mul x y
  simpa only [coordinateClip, Pi.sub_apply, Function.eval, dist_eq_norm,
    NNReal.coe_one, one_mul] using hi

theorem continuous_coordinateClip (n : ℕ) (R : ℝ≥0) :
    Continuous (@coordinateClip n R) := (lipschitzWith_coordinateClip n R).continuous

theorem norm_coordinateClip_le_radius {n : ℕ} (R : ℝ≥0) (z : Fin n → ℝ) :
    ‖coordinateClip R z‖ ≤ (R : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg R.coe_nonneg).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by linarith [R.coe_nonneg]) (min_le_left _ _)⟩

theorem coordinateClip_zero (n : ℕ) (R : ℝ≥0) :
    coordinateClip R (0 : Fin n → ℝ) = 0 := by
  funext i
  simp only [coordinateClip, Pi.zero_apply, min_eq_right R.coe_nonneg,
    max_eq_right (neg_nonpos.mpr R.coe_nonneg)]

theorem norm_coordinateClip_le {n : ℕ} (R : ℝ≥0) (z : Fin n → ℝ) :
    ‖coordinateClip R z‖ ≤ ‖z‖ := by
  have h := (lipschitzWith_coordinateClip n R).dist_le_mul z 0
  simpa only [coordinateClip_zero, dist_zero_right, NNReal.coe_one, one_mul] using h

theorem coordinateClip_eq_self {n : ℕ} (R : ℝ≥0) (z : Fin n → ℝ)
    (hz : ‖z‖ ≤ (R : ℝ)) : coordinateClip R z = z := by
  funext i
  have hi : ‖z i‖ ≤ (R : ℝ) := (norm_le_pi_norm z i).trans hz
  rw [Real.norm_eq_abs] at hi
  simp only [coordinateClip, min_eq_right (abs_le.mp hi).2, max_eq_right (abs_le.mp hi).1]

/-- Compose a coefficient with the literal coordinate clipping map. -/
def cutoff {n : ℕ} {F : Type*} (R : ℝ≥0) (f : (Fin n → ℝ) → F)
    (z : Fin n → ℝ) : F := f (coordinateClip R z)

theorem cutoff_eq_on_ball {n : ℕ} {F : Type*} (R : ℝ≥0)
    (f : (Fin n → ℝ) → F) (z : Fin n → ℝ) (hz : ‖z‖ ≤ (R : ℝ)) :
    cutoff R f z = f z := by rw [cutoff, coordinateClip_eq_self R z hz]

theorem cutoffs_agree_on_ball {n : ℕ} {F : Type*} (R S : ℝ≥0) (hRS : R ≤ S)
    (f : (Fin n → ℝ) → F) (z : Fin n → ℝ) (hz : ‖z‖ ≤ (R : ℝ)) :
    cutoff R f z = cutoff S f z := by
  rw [cutoff_eq_on_ball R f z hz, cutoff_eq_on_ball S f z (hz.trans hRS)]

theorem lipschitzWith_cutoff {n : ℕ} {F : Type*} [PseudoEMetricSpace F]
    (R L : ℝ≥0) (f : (Fin n → ℝ) → F) (hf : LipschitzWith L f) :
    LipschitzWith L (cutoff R f) := by
  change LipschitzWith L (f ∘ coordinateClip R)
  simpa only [mul_one] using hf.comp (lipschitzWith_coordinateClip n R)

theorem continuous_cutoff {n : ℕ} {F : Type*} [TopologicalSpace F]
    (R : ℝ≥0) (f : (Fin n → ℝ) → F) (hf : Continuous f) :
    Continuous (cutoff R f) := hf.comp (continuous_coordinateClip n R)

theorem norm_cutoff_le_lipschitz {n : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    (R L : ℝ≥0) (f : (Fin n → ℝ) → F) (hf : LipschitzWith L f) (z : Fin n → ℝ) :
    ‖cutoff R f z‖ ≤ ‖f 0‖ + (L : ℝ) * R := by
  have h := hf.dist_le_mul (coordinateClip R z) 0
  rw [dist_eq_norm, dist_zero_right] at h
  calc
    _ ≤ ‖f (coordinateClip R z) - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
    _ ≤ (L : ℝ) * ‖coordinateClip R z‖ + ‖f 0‖ := by linarith only [h]
    _ ≤ (L : ℝ) * R + ‖f 0‖ := by gcongr; exact norm_coordinateClip_le_radius R z
    _ = _ := add_comm _ _

theorem norm_cutoff_le_nnreal_bound {n : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    (R L : ℝ≥0) (f : (Fin n → ℝ) → F) (hf : LipschitzWith L f) (z : Fin n → ℝ) :
    ‖cutoff R f z‖ ≤ ((‖f 0‖₊ + L * R : ℝ≥0) : ℝ) := by
  simpa only [NNReal.coe_add, NNReal.coe_mul, coe_nnnorm] using
    norm_cutoff_le_lipschitz R L f hf z

/-- A linear-growth constant that is independent of the cutoff radius. -/
theorem norm_cutoff_le_linearGrowth {n : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    (R C A : ℝ≥0) (f : (Fin n → ℝ) → F)
    (hf : ∀ z, ‖f z‖ ≤ (C : ℝ) + (A : ℝ) * ‖z‖) (z : Fin n → ℝ) :
    ‖cutoff R f z‖ ≤ (C : ℝ) + (A : ℝ) * ‖z‖ := by
  calc
    _ ≤ (C : ℝ) + (A : ℝ) * ‖coordinateClip R z‖ := hf _
    _ ≤ (C : ℝ) + (A : ℝ) * ‖z‖ := by gcongr; exact norm_coordinateClip_le R z

theorem norm_cutoff_le_linearGrowth_bound {n : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    (R C A : ℝ≥0) (f : (Fin n → ℝ) → F)
    (hf : ∀ z, ‖f z‖ ≤ (C : ℝ) + (A : ℝ) * ‖z‖) (z : Fin n → ℝ) :
    ‖cutoff R f z‖ ≤ ((C + A * R : ℝ≥0) : ℝ) := by
  calc
    _ ≤ (C : ℝ) + (A : ℝ) * ‖coordinateClip R z‖ := hf _
    _ ≤ (C : ℝ) + (A : ℝ) * R := by gcongr; exact norm_coordinateClip_le_radius R z
    _ = _ := by simp

end MatrixBougerol.FiniteDimensionalCutoffs
