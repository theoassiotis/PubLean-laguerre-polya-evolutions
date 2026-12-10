module

public import OV.ReciprocalLaguerreIntegral
public import OV.EnsembleConsistencyReduction

/-! # Exact adjacent inverse-Laguerre integral

The one-body weight and the actual Dixon–Anderson density are integrated
against the larger row. All source parameters and the scale exp(-2/x) are
preserved. This is a pointwise identity at every simple positive lower row;
measure composition and null-set transport remain separate.
-/

@[expose] public section

open Matrix MeasureTheory Finset
open scoped ENNReal

namespace OV.Ensembles

open OV.Orbital

/-- The larger-row raw inverse-Laguerre weight times the Dixon–Anderson
density. On the positive interlacing domain the larger row is in the chamber. -/
noncomputable def ilAdjacentIntegrand {N : ℕ} (β η : ℝ) (x : Tuple N)
    (y : Fin (N + 1) → ℝ) : ℝ :=
  (∏ j, (y j) ^ (-η - β * (N : ℝ) - 2) * Real.exp (-2 / y j)) *
    vandermondePower β y * dixonAndersonDensityReal (β / 2) y x.x

/-- Exact proportionality constant for the unnormalized adjacent row integral. -/
noncomputable def ilAdjacentConstant (β η : ℝ) (N : ℕ) : ℝ :=
  Real.Gamma (((N : ℝ) + 1) * (β / 2)) * Real.Gamma (η + (N : ℝ) * (β / 2) + 1) /
    (Real.Gamma (β / 2) * (2 : ℝ) ^ (η + (N : ℝ) * β + 1))

theorem ilAdjacentConstant_pos (β : ℝ) (hβ : 0 < β) (η : ILParameter) (N : ℕ) :
    0 < ilAdjacentConstant β η.value N := by
  have hθ : 0 < β / 2 := div_pos hβ (by norm_num)
  have hσ : 0 < η.value + (N : ℝ) * (β / 2) + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hθ.le
    linarith [η.admissible]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (mul_pos (by positivity) hθ))
    (Real.Gamma_pos_of_pos hσ))
    (mul_pos (Real.Gamma_pos_of_pos hθ) (Real.rpow_pos_of_pos (by norm_num) _))

theorem ilAdjacentIntegrand_factorization {N : ℕ} (β η : ℝ)
    (x : Tuple N) (y : Fin (N + 1) → ℝ) (hy : y ∈ PositiveUpperGapCoordinates x) :
    ilAdjacentIntegrand β η x y =
      (Real.Gamma (((N : ℝ) + 1) * (β / 2)) / Real.Gamma (β / 2) ^ (N + 1) *
        |(Matrix.vandermonde x.x).det|) *
          reciprocalLaguerreWeight (η + (N : ℝ) * (β / 2) + 1) (β / 2) 2 x y := by
  have hyi : Function.Injective y :=
    (Fin.strictAnti_iff_succ_lt.mpr (fun i => (hy.1 i).2.trans (hy.1 i).1)).injective
  have hD : 0 < |(Matrix.vandermonde y).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hyi)
  have hd : |(Matrix.vandermonde y).det| ^ β *
      |(Matrix.vandermonde y).det| ^ (1 - 2 * (β / 2)) = |(Matrix.vandermonde y).det| := by
    rw [← Real.rpow_add hD]
    convert Real.rpow_one |(Matrix.vandermonde y).det| using 2; ring
  have he : (∑ j, -2 / y j) = -2 * ∑ j, (y j)⁻¹ := by
    simp only [div_eq_mul_inv, Finset.mul_sum]
  have hp : -η - β * (N : ℝ) - 2 =
      -(η + (N : ℝ) * (β / 2) + 1) - (N : ℝ) * (β / 2) - 1 := by ring
  rw [ilAdjacentIntegrand, vandermondePower_eq_abs_det_rpow, Finset.prod_mul_distrib,
    ← Real.exp_sum, he, hp, dixonAndersonDensityReal, reciprocalLaguerreWeight]
  calc
    _ = (Real.Gamma (((N : ℝ) + 1) * (β / 2)) / Real.Gamma (β / 2) ^ (N + 1) *
          |(Matrix.vandermonde x.x).det|) *
        (|(Matrix.vandermonde y).det| ^ β * |(Matrix.vandermonde y).det| ^ (1 - 2 * (β / 2))) *
          (∏ j, y j ^ (-(η + (N : ℝ) * (β / 2) + 1) - (N : ℝ) * (β / 2) - 1)) *
            (∏ i, ∏ j, |x.x i - y j| ^ (β / 2 - 1)) * Real.exp (-2 * ∑ j, (y j)⁻¹) := by
      ring
    _ = _ := by rw [hd]; ring

/-- The exact source inverse-Laguerre exponent after the reciprocal integral. -/
theorem reciprocal_laguerre_integral_inverse_parameters {N : ℕ} (β : ℝ) (hβ : 0 < β)
    (η : ILParameter) (x : Tuple N) (hx : StrictAnti x.x) (hx0 : ∀ i, 0 < x.x i) :
    ∫⁻ y in PositiveUpperGapCoordinates x,
      ENNReal.ofReal (reciprocalLaguerreWeight (η.value + (N : ℝ) * (β / 2) + 1) (β / 2) 2 x y) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(η.value + (N : ℝ) * β + 1)) *
        Real.Gamma (η.value + (N : ℝ) * (β / 2) + 1) * Real.Gamma (β / 2) ^ N *
          |(Matrix.vandermonde x.x).det| ^ (β - 1) *
            (∏ i, (x.x i) ^ (-η.value - β * ((N : ℝ) - 1) - 2)) *
              Real.exp (-2 * ∑ i, (x.x i)⁻¹)) := by
  have hθ : 0 < β / 2 := div_pos hβ (by norm_num)
  have hσ : 0 < η.value + (N : ℝ) * (β / 2) + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hθ.le
    linarith [η.admissible]
  have he := reciprocal_laguerre_integral_source
    (η.value + (N : ℝ) * (β / 2) + 1) (β / 2) 2 hσ hθ (by norm_num) x hx hx0
  have h1 : -(η.value + (N : ℝ) * (β / 2) + 1 + (N : ℝ) * (β / 2)) =
      -(η.value + (N : ℝ) * β + 1) := by ring
  have h2 : 2 * (β / 2) - 1 = β - 1 := by ring
  have h3 : -(η.value + (N : ℝ) * (β / 2) + 1) - ((N : ℝ) - 2) * (β / 2) - 1 =
      -η.value - β * ((N : ℝ) - 1) - 2 := by ring
  rwa [h1, h2, h3] at he

/-- Checks that the raw integrand uses the existing ensemble definition. -/
theorem ilAdjacentIntegrand_eq_weight_density {N : ℕ} (β η : ℝ) (x : Tuple N)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ PositiveUpperGapCoordinates x) :
    ilAdjacentIntegrand β η x y = ilWeight β η (upperGapTuple x y hy.1) *
      dixonAndersonDensityReal (β / 2) y x.x := by
  have he : ((N + 1 : ℕ) : ℝ) - 1 = (N : ℝ) := by push_cast; ring
  simp only [ilAdjacentIntegrand, ilWeight, upperGapTuple, he, hy.2, implies_true, ite_true]

/-- The full adjacent IL integral, including the Dixon–Anderson Gamma
normalizer, equals an explicit positive constant times the lower raw weight. -/
theorem inverseLaguerre_adjacent_integral {N : ℕ} (β : ℝ) (hβ : 0 < β)
    (η : ILParameter) (x : Tuple N) (hx : StrictAnti x.x) (hx0 : ∀ i, 0 < x.x i) :
    ∫⁻ y in PositiveUpperGapCoordinates x, ENNReal.ofReal (ilAdjacentIntegrand β η.value x y) =
      ENNReal.ofReal (ilAdjacentConstant β η.value N * ilWeight β η.value x) := by
  have hθ : 0 < β / 2 := div_pos hβ (by norm_num)
  have hΓ := Real.Gamma_pos_of_pos hθ
  have hΓt := Real.Gamma_pos_of_pos (mul_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1) hθ)
  have hD : 0 < |(Matrix.vandermonde x.x).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective)
  have hc : 0 ≤ Real.Gamma (((N : ℝ) + 1) * (β / 2)) / Real.Gamma (β / 2) ^ (N + 1) *
      |(Matrix.vandermonde x.x).det| := by positivity
  have hd : |(Matrix.vandermonde x.x).det| * |(Matrix.vandermonde x.x).det| ^ (β - 1) =
      |(Matrix.vandermonde x.x).det| ^ β := by
    conv_lhs => lhs; rw [← Real.rpow_one |(Matrix.vandermonde x.x).det|]
    rw [← Real.rpow_add hD]
    congr 1
    ring
  have hC : Real.Gamma (((N : ℝ) + 1) * (β / 2)) / Real.Gamma (β / 2) ^ (N + 1) *
      ((2 : ℝ) ^ (-(η.value + (N : ℝ) * β + 1)) *
        Real.Gamma (η.value + (N : ℝ) * (β / 2) + 1) * Real.Gamma (β / 2) ^ N) =
      ilAdjacentConstant β η.value N := by
    rw [ilAdjacentConstant, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), pow_succ]
    field_simp [hΓ.ne']
  calc
    _ = ∫⁻ y in PositiveUpperGapCoordinates x,
        ENNReal.ofReal (Real.Gamma (((N : ℝ) + 1) * (β / 2)) / Real.Gamma (β / 2) ^ (N + 1) *
          |(Matrix.vandermonde x.x).det|) *
        ENNReal.ofReal (reciprocalLaguerreWeight (η.value + (N : ℝ) * (β / 2) + 1) (β / 2) 2 x y) := by
      apply setLIntegral_congr_fun (isOpen_positiveUpperGapCoordinates x).measurableSet
      intro y hy
      dsimp only
      rw [ilAdjacentIntegrand_factorization β η.value x y hy, ENNReal.ofReal_mul hc]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        reciprocal_laguerre_integral_inverse_parameters β hβ η x hx hx0,
        ← ENNReal.ofReal_mul hc]
      congr 1
      rw [ilWeight, ite_eq_left hx0, vandermondePower_eq_abs_det_rpow,
        Finset.prod_mul_distrib, ← Real.exp_sum]
      have he : (∑ i, -2 / x.x i) = -2 * ∑ i, (x.x i)⁻¹ := by
        simp only [div_eq_mul_inv, Finset.mul_sum]
      rw [he, ← hC, ← hd]
      ring

end OV.Ensembles
