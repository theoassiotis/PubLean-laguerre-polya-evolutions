module

public import OV.LaguerreIntegralFactorization

/-! # Neretin's positive Laguerre interlacing integral

The real-parameter instance of Neretin (math/0301070), equation (2.5), proved
by the reverse interlacing chart and normalized Gamma product. This is the
integral needed after reciprocation in the inverse-Laguerre application.
-/

@[expose] public section

open Matrix MeasureTheory Finset
open scoped ENNReal

namespace OV.Orbital

/-- Neretin equation (2.5), initially in the factor form naturally produced by
the normalized Gamma densities. All dimensions, including N=0, are covered. -/
theorem neretin_laguerre_integral {N : ℕ} (σ θ ψ : ℝ)
    (hσ : 0 < σ) (hθ : 0 < θ) (hψ : 0 < ψ)
    (x : Tuple N) (hx : StrictAnti x.x) (hx0 : ∀ i, 0 < x.x i) :
    ∫⁻ y in PositiveUpperGapCoordinates x,
      ENNReal.ofReal (laguerreInterlacingWeight σ θ ψ x y) =
        ENNReal.ofReal (laguerreRootFactor σ θ ψ x) := by
  have he := lintegral_laguerreRootMap x hx hx0
    (fun u => ENNReal.ofReal (mixedGammaPDFReal N σ θ ψ u))
  rw [lintegral_mixedGammaPDFReal N σ θ ψ hσ hθ hψ] at he
  calc
    _ = ∫⁻ y in PositiveUpperGapCoordinates x,
        ENNReal.ofReal (laguerreRootFactor σ θ ψ x) *
          (ENNReal.ofReal (|(Matrix.vandermonde y).det| /
            (|(Matrix.vandermonde x.x).det| * ∏ i, x.x i)) *
              ENNReal.ofReal (mixedGammaPDFReal N σ θ ψ (laguerreRootMap x y))) := by
      apply setLIntegral_congr_fun (isOpen_positiveUpperGapCoordinates x).measurableSet
      intro y hy
      dsimp only
      rw [laguerreInterlacingWeight_factorization σ θ ψ hσ hθ hψ x hx hx0 y hy,
        ENNReal.ofReal_mul (mul_nonneg (laguerreRootFactor_pos σ θ ψ hσ hθ hψ x hx hx0).le
          (div_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg (fun i _ => (hx0 i).le))))),
        ENNReal.ofReal_mul (laguerreRootFactor_pos σ θ ψ hσ hθ hψ x hx hx0).le, mul_assoc]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← he, mul_one]

/-- The lower-row factor with the explicit Gamma/rate constant in the source. -/
theorem laguerreRootFactor_eq_source {N : ℕ} (σ θ ψ : ℝ)
    (hσ : 0 < σ) (hθ : 0 < θ) (hψ : 0 < ψ) (x : Tuple N) :
    laguerreRootFactor σ θ ψ x =
      ψ ^ (-(σ + (N : ℝ) * θ)) * Real.Gamma σ * (Real.Gamma θ) ^ N *
        |(Matrix.vandermonde x.x).det| ^ (2 * θ - 1) *
        (∏ i, (x.x i) ^ (σ + θ - 1)) * Real.exp (-ψ * ∑ i, x.x i) := by
  have hpow : ψ ^ (σ + (N : ℝ) * θ) = ψ ^ σ * (ψ ^ θ) ^ N := by
    rw [Real.rpow_add hψ]
    congr 1
    rw [← Real.rpow_mul_natCast hψ.le]
    congr 1
    ring
  rw [Real.rpow_neg hψ.le, hpow, laguerreRootFactor, mixedGammaPrefactor]
  have hΓσ := (Real.Gamma_pos_of_pos hσ).ne'
  have hΓθ := (Real.Gamma_pos_of_pos hθ).ne'
  have hpσ := (Real.rpow_pos_of_pos hψ σ).ne'
  have hpθ := (Real.rpow_pos_of_pos hψ θ).ne'
  simp only [div_eq_mul_inv, mul_pow, inv_pow, _root_.mul_inv_rev, inv_inv]
  field_simp [hΓσ, hΓθ, hpσ, hpθ]

/-- The implementation's determinant and separated exponential are exactly
the positive Vandermonde and one-body product in Neretin equation (2.5). -/
theorem laguerreInterlacingWeight_eq_source {N : ℕ} (σ θ ψ : ℝ) (x : Tuple N)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ PositiveUpperGapCoordinates x) :
    laguerreInterlacingWeight σ θ ψ x y =
      (∏ j, (y j) ^ (σ - 1) * Real.exp (-ψ * y j)) *
        (∏ p ∈ OV.Ensembles.indexPairs (N + 1), (y p.1 - y p.2)) *
          (∏ i, ∏ j, |x.x i - y j| ^ (θ - 1)) := by
  have ha : Antitone y := (upperGapTuple x y hy.1).ordered
  rw [laguerreInterlacingWeight, abs_det_vandermonde_of_antitone y ha, Finset.prod_mul_distrib,
    ← Real.exp_sum, ← Finset.mul_sum]
  ring

/-- The needed real/common-theta case of Neretin equation (2.5), displaying
the literal integrand and Gamma constant rather than auxiliary factors. -/
theorem neretin_laguerre_integral_source {N : ℕ} (σ θ ψ : ℝ)
    (hσ : 0 < σ) (hθ : 0 < θ) (hψ : 0 < ψ)
    (x : Tuple N) (hx : StrictAnti x.x) (hx0 : ∀ i, 0 < x.x i) :
    ∫⁻ y in PositiveUpperGapCoordinates x,
      ENNReal.ofReal ((∏ j, (y j) ^ (σ - 1) * Real.exp (-ψ * y j)) *
        (∏ p ∈ OV.Ensembles.indexPairs (N + 1), (y p.1 - y p.2)) *
          (∏ i, ∏ j, |x.x i - y j| ^ (θ - 1))) =
      ENNReal.ofReal (ψ ^ (-(σ + (N : ℝ) * θ)) * Real.Gamma σ * Real.Gamma θ ^ N *
        |(Matrix.vandermonde x.x).det| ^ (2 * θ - 1) *
          (∏ i, (x.x i) ^ (σ + θ - 1)) * Real.exp (-ψ * ∑ i, x.x i)) := by
  calc
    _ = ∫⁻ y in PositiveUpperGapCoordinates x,
        ENNReal.ofReal (laguerreInterlacingWeight σ θ ψ x y) := by
      apply setLIntegral_congr_fun (isOpen_positiveUpperGapCoordinates x).measurableSet
      intro y hy
      dsimp only
      rw [laguerreInterlacingWeight_eq_source σ θ ψ x y hy]
    _ = _ := by
      rw [neretin_laguerre_integral σ θ ψ hσ hθ hψ x hx hx0,
        laguerreRootFactor_eq_source σ θ ψ hσ hθ hψ x]

/-- The exact real-parameter specialization required after taking reciprocals
in the inverse-Laguerre calculation. It uses the full eta>-1, beta>0 range. -/
theorem neretin_laguerre_integral_inverse_parameters {N : ℕ} (β : ℝ) (hβ : 0 < β)
    (η : OV.Ensembles.ILParameter) (x : Tuple N) (hx : StrictAnti x.x) (hx0 : ∀ i, 0 < x.x i) :
    ∫⁻ y in PositiveUpperGapCoordinates x,
      ENNReal.ofReal (laguerreInterlacingWeight (η.value + (N : ℝ) * (β / 2) + 1) (β / 2) 2 x y) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(η.value + (N : ℝ) * β + 1)) *
        Real.Gamma (η.value + (N : ℝ) * (β / 2) + 1) * Real.Gamma (β / 2) ^ N *
          |(Matrix.vandermonde x.x).det| ^ (β - 1) *
            (∏ i, (x.x i) ^ (η.value + ((N : ℝ) + 1) * β / 2)) * Real.exp (-2 * ∑ i, x.x i)) := by
  have hθ : 0 < β / 2 := div_pos hβ (by norm_num)
  have hσ : 0 < η.value + (N : ℝ) * (β / 2) + 1 := by
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hθ.le
    linarith [η.admissible]
  have he := neretin_laguerre_integral (η.value + (N : ℝ) * (β / 2) + 1) (β / 2) 2
    hσ hθ (by norm_num) x hx hx0
  rw [laguerreRootFactor_eq_source _ _ _ hσ hθ (by norm_num)] at he
  have h1 : -(η.value + (N : ℝ) * (β / 2) + 1 + (N : ℝ) * (β / 2)) =
      -(η.value + (N : ℝ) * β + 1) := by ring
  have h2 : 2 * (β / 2) - 1 = β - 1 := by ring
  have h3 : η.value + (N : ℝ) * (β / 2) + 1 + β / 2 - 1 =
      η.value + ((N : ℝ) + 1) * β / 2 := by ring
  rwa [h1, h2, h3] at he

end OV.Orbital
