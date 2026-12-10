module

public import OV.ReciprocalLaguerreWeight

/-! # Reciprocal Laguerre interlacing integral

This is the positive larger-row integral required for inverse-Laguerre
consistency. The next step is composing the actual orbital kernel by Tonelli.
-/

@[expose] public section

open Matrix MeasureTheory Finset
open scoped ENNReal

namespace OV.Orbital

theorem lintegral_reciprocalLaguerreWeight {N : ℕ} (σ θ ψ : ℝ)
    (hσ : 0 < σ) (hθ : 0 < θ) (hψ : 0 < ψ)
    (x : Tuple N) (hx : StrictAnti x.x) (hx0 : ∀ i, 0 < x.x i) :
    ∫⁻ y in PositiveUpperGapCoordinates x,
      ENNReal.ofReal (reciprocalLaguerreWeight σ θ ψ x y) =
        ENNReal.ofReal ((∏ i, (x.x i) ^ (((N : ℝ) + 1) * (θ - 1))) *
          laguerreRootFactor σ θ ψ (reciprocalTuple x hx0)) := by
  have he := lintegral_reciprocalReverse (reciprocalTuple x hx0)
    (reciprocalReverse_pos x.x hx0)
    (fun y => ENNReal.ofReal (reciprocalLaguerreWeight σ θ ψ x y))
  rw [reciprocalTuple_involutive] at he
  rw [he]
  calc
    _ = ∫⁻ y in PositiveUpperGapCoordinates (reciprocalTuple x hx0),
        ENNReal.ofReal (∏ i, (x.x i) ^ (((N : ℝ) + 1) * (θ - 1))) *
          ENNReal.ofReal (laguerreInterlacingWeight σ θ ψ (reciprocalTuple x hx0) y) := by
      apply setLIntegral_congr_fun
        (isOpen_positiveUpperGapCoordinates (reciprocalTuple x hx0)).measurableSet
      intro y hy
      dsimp only
      rw [← ENNReal.ofReal_mul (Finset.prod_nonneg (fun j _ => inv_nonneg.mpr (sq_nonneg _))),
        reciprocalLaguerreWeight_factorization σ θ ψ x hx0 y hy.2,
        ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hx0 i).le _))]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        neretin_laguerre_integral σ θ ψ hσ hθ hψ (reciprocalTuple x hx0)
          (reciprocalReverse_strictAnti x.x hx hx0) (reciprocalReverse_pos x.x hx0),
        ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hx0 i).le _))]

/-- Evaluation of the transported lower-row factor in the original coordinates.
The natural N-1 Vandermonde count is handled also at N=0. -/
theorem reciprocalLaguerreRootFactor_eq_source {N : ℕ} (σ θ ψ : ℝ)
    (hσ : 0 < σ) (hθ : 0 < θ) (hψ : 0 < ψ)
    (x : Tuple N) (hx0 : ∀ i, 0 < x.x i) :
    (∏ i, (x.x i) ^ (((N : ℝ) + 1) * (θ - 1))) *
        laguerreRootFactor σ θ ψ (reciprocalTuple x hx0) =
      ψ ^ (-(σ + (N : ℝ) * θ)) * Real.Gamma σ * Real.Gamma θ ^ N *
        |(Matrix.vandermonde x.x).det| ^ (2 * θ - 1) *
          (∏ i, (x.x i) ^ (-σ - ((N : ℝ) - 2) * θ - 1)) *
            Real.exp (-ψ * ∑ i, (x.x i)⁻¹) := by
  have hp : (∏ i, (x.x i) ^ (((N : ℝ) + 1) * (θ - 1))) *
      (∏ i, ((x.x i)⁻¹) ^ (σ + θ - 1)) /
        (∏ i, (x.x i) ^ (N - 1)) ^ (2 * θ - 1) =
          ∏ i, (x.x i) ^ (-σ - ((N : ℝ) - 2) * θ - 1) := by
    rw [rpow_finset_prod univ (fun i => (x.x i) ^ (N - 1))
      (fun i _ => pow_nonneg (hx0 i).le _) _,
      ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hN : 1 ≤ N := by have := i.isLt; omega
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast_mul (hx0 i).le,
      ← Real.rpow_add (hx0 i), ← Real.rpow_sub (hx0 i), Nat.cast_sub hN]
    push_cast
    congr 1
    ring
  rw [laguerreRootFactor_eq_source σ θ ψ hσ hθ hψ]
  change _ * (ψ ^ (-(σ + (N : ℝ) * θ)) * Real.Gamma σ * Real.Gamma θ ^ N *
    |(Matrix.vandermonde (reciprocalReverse x.x)).det| ^ (2 * θ - 1) *
      (∏ i, reciprocalReverse x.x i ^ (σ + θ - 1)) *
        Real.exp (-ψ * ∑ i, reciprocalReverse x.x i)) = _
  rw [abs_det_vandermonde_reciprocalReverse x.x hx0,
    Real.div_rpow (abs_nonneg _) (Finset.prod_nonneg (fun i _ => pow_nonneg (hx0 i).le _)),
    reciprocalReverse_prod x.x (fun t => t ^ (σ + θ - 1)), reciprocalReverse_sum]
  rw [← hp]
  ring

/-- Explicit reciprocal Laguerre integral with its full Gamma constant. -/
theorem reciprocal_laguerre_integral_source {N : ℕ} (σ θ ψ : ℝ)
    (hσ : 0 < σ) (hθ : 0 < θ) (hψ : 0 < ψ)
    (x : Tuple N) (hx : StrictAnti x.x) (hx0 : ∀ i, 0 < x.x i) :
    ∫⁻ y in PositiveUpperGapCoordinates x,
      ENNReal.ofReal (reciprocalLaguerreWeight σ θ ψ x y) =
        ENNReal.ofReal (ψ ^ (-(σ + (N : ℝ) * θ)) * Real.Gamma σ * Real.Gamma θ ^ N *
          |(Matrix.vandermonde x.x).det| ^ (2 * θ - 1) *
            (∏ i, (x.x i) ^ (-σ - ((N : ℝ) - 2) * θ - 1)) *
              Real.exp (-ψ * ∑ i, (x.x i)⁻¹)) := by
  rw [lintegral_reciprocalLaguerreWeight σ θ ψ hσ hθ hψ x hx hx0,
    reciprocalLaguerreRootFactor_eq_source σ θ ψ hσ hθ hψ x hx0]

end OV.Orbital
