module

public import OV.EnsemblePositiveMass
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Inverse-Gamma integrability with the inverse-Laguerre scale

The substitution x -> 1/x and its exact Jacobian reduce
x^(-r-2) exp(-2/x) to x^r exp(-2x), for the sharp condition r>-1.
-/

@[expose] public section

open MeasureTheory Set

namespace OV.Ensembles

noncomputable def inverseGammaWeight (r x : ℝ) : ℝ := x ^ (-r - 2) * Real.exp (-2 / x)

theorem inv_image_Ioi : (fun x : ℝ => x⁻¹) '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact inv_pos.mpr hy
  · intro hx
    exact ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩

theorem inverseGamma_jacobian (r x : ℝ) (hx : 0 < x) :
    |-(x ^ 2)⁻¹| * inverseGammaWeight r x⁻¹ = x ^ r * Real.exp (-2 * x) := by
  unfold inverseGammaWeight
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx)),
    ← Real.rpow_neg_eq_inv_rpow, div_inv_eq_mul]
  have hp : (x ^ 2)⁻¹ = x ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hx.le, Real.rpow_two]
  rw [hp, ← mul_assoc, ← Real.rpow_add hx]
  congr 1
  congr 1
  ring

theorem integrableOn_inverseGammaWeight (r : ℝ) (hr : -1 < r) :
    IntegrableOn (inverseGammaWeight r) (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) (Ioi 0) x :=
    fun x hx => (hasDerivAt_inv (ne_of_gt hx)).hasDerivWithinAt
  have hi : InjOn (fun x : ℝ => x⁻¹) (Ioi 0) :=
    fun _ _ _ _ he => inv_injective he
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hd hi (inverseGammaWeight r)
  rw [inv_image_Ioi] at he
  apply he.mpr
  have hg : IntegrableOn (fun x : ℝ => x ^ r * Real.exp (-2 * x)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := r) (p := 1) (b := 2)
        hr (by norm_num) (by norm_num))
  apply hg.congr_fun _ measurableSet_Ioi
  intro x hx
  exact (inverseGamma_jacobian r x hx).symm

/-- A two-term bound convenient for every nonnegative real beta exponent. -/
theorem one_add_rpow_le (x p : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p) :
    (1 + x) ^ p ≤ (2 : ℝ) ^ p * (1 + x ^ p) := by
  by_cases h : x ≤ 1
  · calc
      _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ ≤ _ := by
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p, Real.rpow_nonneg hx p]
  · have hx1 : 1 ≤ x := le_of_lt (lt_of_not_ge h)
    calc
      _ ≤ (2 * x) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = (2 : ℝ) ^ p * x ^ p := Real.mul_rpow (by norm_num) hx
      _ ≤ _ := by nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]

end OV.Ensembles
