module

public import OV.HuaInterlacingIntegral
public import OV.InverseLaguerreConsistency

/-! # Hua–Pickrell adjacent integral in the target paper's conventions -/

@[expose] public section

open Matrix MeasureTheory Finset
open scoped ENNReal

namespace OV.Ensembles

open OV.Orbital

noncomputable def hpAdjacentIntegrand {N : ℕ} (β : ℝ) (s : ℂ) (x : Tuple N)
    (y : Fin (N + 1) → ℝ) : ℝ :=
  (∏ j, hpOneBody β s (N + 1) (y j)) * vandermondePower β y *
    dixonAndersonDensityReal (β / 2) y x.x

/-- Independent of the fixed lower row. Finiteness and positivity will follow
from the actual raw-measure identity and its already proved finite masses. -/
noncomputable def hpAdjacentConstant (β : ℝ) (s : ℂ) (N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.Gamma (((N : ℝ) + 1) * (β / 2)) / Real.Gamma (β / 2) ^ (N + 1)) *
    huaIntegralConstant N (s.re + hpShift β (N + 1)) s.im (β / 2)

theorem hpAdjacentIntegrand_eq_weight_density {N : ℕ} (β : ℝ) (s : ℂ) (x : Tuple N)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    hpAdjacentIntegrand β s x y = hpWeight β s (upperGapTuple x y hy) *
      dixonAndersonDensityReal (β / 2) y x.x := rfl

theorem hpAdjacentIntegrand_factorization {N : ℕ} (β : ℝ) (s : ℂ) (x : Tuple N)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    hpAdjacentIntegrand β s x y =
      (Real.Gamma (((N : ℝ) + 1) * (β / 2)) / Real.Gamma (β / 2) ^ (N + 1) *
        |(Matrix.vandermonde x.x).det|) *
          huaInterlacingWeight (s.re + hpShift β (N + 1)) s.im (β / 2) x y := by
  have hyi : Function.Injective y :=
    (Fin.strictAnti_iff_succ_lt.mpr (fun i => (hy i).2.trans (hy i).1)).injective
  have hD : 0 < |(Matrix.vandermonde y).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hyi)
  have hd : |(Matrix.vandermonde y).det| ^ β *
      |(Matrix.vandermonde y).det| ^ (1 - 2 * (β / 2)) = |(Matrix.vandermonde y).det| := by
    rw [← Real.rpow_add hD]
    convert Real.rpow_one |(Matrix.vandermonde y).det| using 2; ring
  simp only [hpAdjacentIntegrand, hpOneBody]
  rw [vandermondePower_eq_abs_det_rpow,
    Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum,
    dixonAndersonDensityReal, huaInterlacingWeight]
  calc
    _ = (Real.Gamma (((N : ℝ) + 1) * (β / 2)) / Real.Gamma (β / 2) ^ (N + 1) *
          |(Matrix.vandermonde x.x).det|) *
        (|(Matrix.vandermonde y).det| ^ β * |(Matrix.vandermonde y).det| ^ (1 - 2 * (β / 2))) *
          (∏ j, (1 + (y j)^2) ^ (-(s.re + hpShift β (N + 1)))) *
            (∏ i, ∏ j, |x.x i - y j| ^ (β / 2 - 1)) * Real.exp (2 * s.im * ∑ j, Real.arctan (y j)) := by ring
    _ = _ := by rw [hd]; ring

/-- Exact matching of the dimension shift in the two adjacent HP weights. -/
theorem hpLowerFactor_identity {N : ℕ} (β : ℝ) (s : ℂ) (x : Tuple N) (hx : StrictAnti x.x) :
    |(Matrix.vandermonde x.x).det| *
        huaLowerFactor (s.re + hpShift β (N + 1)) s.im (β / 2) x = hpWeight β s x := by
  have hD : 0 < |(Matrix.vandermonde x.x).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective)
  have hd : |(Matrix.vandermonde x.x).det| * |(Matrix.vandermonde x.x).det| ^ (2 * (β / 2) - 1) =
      |(Matrix.vandermonde x.x).det| ^ β := by
    conv_lhs => lhs; rw [← Real.rpow_one |(Matrix.vandermonde x.x).det|]
    rw [← Real.rpow_add hD]
    congr 1
    ring
  have he : -(s.re + hpShift β (N + 1)) + β / 2 = -(s.re + hpShift β N) := by
    unfold hpShift
    push_cast
    ring
  rw [huaLowerFactor, he, hpWeight, vandermondePower_eq_abs_det_rpow]
  simp only [hpOneBody, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  rw [← hd]
  ring

theorem huaPickrell_adjacent_integral {N : ℕ} (β : ℝ) (hβ : 0 < β)
    (s : HPParameter) (x : Tuple N) (hx : StrictAnti x.x) :
    ∫⁻ y in UpperGapCoordinates x, ENNReal.ofReal (hpAdjacentIntegrand β s.value x y) =
      hpAdjacentConstant β s.value N * ENNReal.ofReal (hpWeight β s.value x) := by
  have hθ : 0 < β / 2 := div_pos hβ (by norm_num)
  have hΓ := Real.Gamma_pos_of_pos hθ
  have hΓt := Real.Gamma_pos_of_pos (mul_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1) hθ)
  have hc : 0 ≤ Real.Gamma (((N : ℝ) + 1) * (β / 2)) / Real.Gamma (β / 2) ^ (N + 1) := by positivity
  calc
    _ = ∫⁻ y in UpperGapCoordinates x,
        ENNReal.ofReal (Real.Gamma (((N : ℝ) + 1) * (β / 2)) / Real.Gamma (β / 2) ^ (N + 1) *
          |(Matrix.vandermonde x.x).det|) *
        ENNReal.ofReal (huaInterlacingWeight (s.value.re + hpShift β (N + 1)) s.value.im (β / 2) x y) := by
      apply setLIntegral_congr_fun (isOpen_upperGapCoordinates x).measurableSet
      intro y hy
      dsimp only
      rw [hpAdjacentIntegrand_factorization β s.value x y hy,
        ENNReal.ofReal_mul (mul_nonneg hc (abs_nonneg _))]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        hua_interlacing_integral _ _ _ x hx, hpAdjacentConstant,
        ENNReal.ofReal_mul hc, ← hpLowerFactor_identity β s.value x hx,
        ENNReal.ofReal_mul (abs_nonneg _)]
      ring

end OV.Ensembles
