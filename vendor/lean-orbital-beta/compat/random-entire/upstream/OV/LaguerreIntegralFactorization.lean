module

public import OV.LaguerreProductIdentities

/-! # Factorization of Neretin's Laguerre interlacing integral -/

@[expose] public section

open Matrix Finset

namespace OV.Orbital

noncomputable def laguerreInterlacingWeight {N : ℕ} (σ θ ψ : ℝ) (x : Tuple N)
    (y : Fin (N + 1) → ℝ) : ℝ :=
  |(Matrix.vandermonde y).det| * (∏ j, (y j) ^ (σ - 1)) *
    (∏ i, ∏ j, |x.x i - y j| ^ (θ - 1)) * Real.exp (-ψ * ∑ j, y j)

noncomputable def laguerreRootFactor {N : ℕ} (σ θ ψ : ℝ) (x : Tuple N) : ℝ :=
  |(Matrix.vandermonde x.x).det| ^ (2 * θ - 1) *
    (∏ i, (x.x i) ^ (σ + θ - 1)) * Real.exp (-ψ * ∑ i, x.x i) /
      mixedGammaPrefactor N σ θ ψ

theorem laguerreRootFactor_pos {N : ℕ} (σ θ ψ : ℝ) (hσ : 0 < σ) (hθ : 0 < θ) (hψ : 0 < ψ)
    (x : Tuple N) (hx : StrictAnti x.x) (hx0 : ∀ i, 0 < x.x i) : 0 < laguerreRootFactor σ θ ψ x := by
  unfold laguerreRootFactor
  apply div_pos _ (mixedGammaPrefactor_pos N σ θ ψ hσ hθ hψ)
  exact mul_pos (mul_pos
    (Real.rpow_pos_of_pos (abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective)) _)
    (Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (hx0 i) _))) (Real.exp_pos _)

/-- Exact separation into the normalized independent Gamma density and the
claimed lower-row factor. This is the algebraic core of the adjacent integral. -/
theorem laguerreInterlacingWeight_factorization {N : ℕ} (σ θ ψ : ℝ)
    (hσ : 0 < σ) (hθ : 0 < θ) (hψ : 0 < ψ)
    (x : Tuple N) (hx : StrictAnti x.x) (hx0 : ∀ i, 0 < x.x i)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ PositiveUpperGapCoordinates x) :
    laguerreInterlacingWeight σ θ ψ x y = laguerreRootFactor σ θ ψ x *
      (|(Matrix.vandermonde y).det| / (|(Matrix.vandermonde x.x).det| * ∏ i, x.x i)) *
        mixedGammaPDFReal N σ θ ψ (laguerreRootMap x y) := by
  have hD : 0 < |(Matrix.vandermonde x.x).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective)
  have hP : 0 < ∏ i, x.x i := Finset.prod_pos (fun i _ => hx0 i)
  have hC := mixedGammaPrefactor_pos N σ θ ψ hσ hθ hψ
  have hs : (∑ j, y j) = (∑ i, x.x i) + ∑ j, laguerreRootMap x y j := by
    have he := laguerreRootMap_sum x y
    linarith
  have hexp : Real.exp (-ψ * ∑ j, y j) =
      Real.exp (-ψ * ∑ i, x.x i) * Real.exp (-ψ * ∑ j, laguerreRootMap x y j) := by
    rw [hs, mul_add, Real.exp_add]
  have hDP : |(Matrix.vandermonde x.x).det| ^ (2 * θ - 1) =
      |(Matrix.vandermonde x.x).det| * |(Matrix.vandermonde x.x).det| ^ (2 * (θ - 1)) := by
    have he : 2 * θ - 1 = 1 + 2 * (θ - 1) := by ring
    rw [he, Real.rpow_add hD, Real.rpow_one]
  have hPP : (∏ i, (x.x i) ^ (σ + θ - 1)) =
      (∏ i, x.x i) * (∏ i, (x.x i) ^ (σ - 1)) * (∏ i, (x.x i) ^ (θ - 1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have he : σ + θ - 1 = (1 + (σ - 1)) + (θ - 1) := by ring
    rw [he, Real.rpow_add (hx0 i), Real.rpow_add (hx0 i), Real.rpow_one]
  rw [laguerreInterlacingWeight, laguerre_product_rpow x hx hx0 y hy,
    laguerre_cross_rpow x hx hx0 y hy, hexp, laguerreRootFactor,
    mixedGammaPDFReal_explicit N σ θ ψ _ (laguerreRootMap_positive x hx hx0 y hy), hDP, hPP]
  field_simp [hD.ne', hP.ne', hC.ne']

end OV.Orbital
