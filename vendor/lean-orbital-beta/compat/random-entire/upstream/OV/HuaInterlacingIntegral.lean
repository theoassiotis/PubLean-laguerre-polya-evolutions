module

public import OV.HuaIntegralFactorization

/-! # Hua interlacing integral up to its universal scalar

The scalar is kept as a nonnegative integral. Its independence of the fixed
lower row, together with the proved positive finite masses and Markov property,
is exactly what is needed for normalized orbital consistency.
-/

@[expose] public section

open Matrix MeasureTheory Finset
open scoped ENNReal

namespace OV.Orbital

noncomputable def huaIntegralConstant (N : ℕ) (p b θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in HuaDomain N, ENNReal.ofReal (huaRootWeight p b θ r)

/-- The real form of the complex conjugate Hua integral. The lower-row
exponent is -p+theta, agreeing with Neretin's derivation in Section 2.6. -/
theorem hua_interlacing_integral {N : ℕ} (p b θ : ℝ) (x : Tuple N) (hx : StrictAnti x.x) :
    ∫⁻ y in UpperGapCoordinates x, ENNReal.ofReal (huaInterlacingWeight p b θ x y) =
      ENNReal.ofReal (huaLowerFactor p b θ x) * huaIntegralConstant N p b θ := by
  have he := lintegral_huaRootMap x hx (fun r => ENNReal.ofReal (huaRootWeight p b θ r))
  change huaIntegralConstant N p b θ = _ at he
  calc
    _ = ∫⁻ y in UpperGapCoordinates x, ENNReal.ofReal (huaLowerFactor p b θ x) *
        (ENNReal.ofReal (|(Matrix.vandermonde y).det| /
          (|(Matrix.vandermonde x.x).det| * ∏ i, (1 + (x.x i)^2))) *
            ENNReal.ofReal (huaRootWeight p b θ (huaRootMap x y))) := by
      apply setLIntegral_congr_fun (isOpen_upperGapCoordinates x).measurableSet
      intro y hy
      dsimp only
      rw [huaInterlacingWeight_factorization p b θ x hx y hy,
        ENNReal.ofReal_mul (mul_nonneg (huaLowerFactor_pos p b θ x hx).le
          (div_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg (fun _ _ => by positivity))))),
        ENNReal.ofReal_mul (huaLowerFactor_pos p b θ x hx).le, mul_assoc]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← he]

end OV.Orbital
