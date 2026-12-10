module

public import OV.GammaRootIntegral

/-! # Separation of the total-Gamma density from the root density -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Finset

namespace OV.Orbital

noncomputable def residueDensityReal {N : ℕ} (θ : ℝ) (y : Fin (N + 1) → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  Real.Gamma ((N + 1 : ℝ) * θ) / Real.Gamma θ ^ (N + 1) *
    (|(Matrix.vandermonde x).det| / |(Matrix.vandermonde y).det|) *
      ∏ j, ((∏ i, (y j - x i)) / topDeleteProduct y j) ^ (θ - 1)

/-- The exact scalar identity in the augmented substitution. The radial
factor is a normalized Gamma density of shape (N+1)*theta and rate one. -/
theorem gammaRoot_density_factorization {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (r : Fin (N + 1) → ℝ) (hr : r ∈ GammaRootDomain y) :
    (r (Fin.last N) ^ N * |(Matrix.vandermonde (fun i : Fin N => r i.castSucc)).det| /
        |(Matrix.vandermonde y.x).det|) *
      (∏ j, gammaPDFReal θ 1 (gammaRootMap y.x r j)) =
      gammaPDFReal ((N + 1 : ℝ) * θ) 1 (r (Fin.last N)) *
        residueDensityReal θ y.x (fun i => r i.castSucc) := by
  let t := r (Fin.last N)
  let d := residueWeights y (gammaRootTuple y r hr)
  have ht : 0 < t := hr.1
  have hd (j) : 0 < d j := residueWeights_pos hy (gammaRootTuple_strictInterlaces y r hr) j
  have hu (j) : 0 < gammaRootMap y.x r j := gammaRootMap_positive y hy r hr j
  have ha : 0 < (N + 1 : ℝ) * θ := mul_pos (by positivity) hθ
  have hp (j : Fin (N + 1)) : gammaPDFReal θ 1 (gammaRootMap y.x r j) =
      (Real.Gamma θ)⁻¹ * (t ^ (θ - 1) * (d j) ^ (θ - 1)) *
        Real.exp (-gammaRootMap y.x r j) := by
    rw [gammaPDFReal, ite_eq_left (hu j).le]
    simp only [Real.one_rpow, one_mul, one_div]
    congr 1
    rw [gammaRootMap_eq_residues y r hr, Real.mul_rpow ht.le (hd j).le]
  have hprod : (∏ j, gammaPDFReal θ 1 (gammaRootMap y.x r j)) =
      (Real.Gamma θ)⁻¹ ^ (N + 1) * (t ^ (θ - 1)) ^ (N + 1) *
        (∏ j, (d j) ^ (θ - 1)) * Real.exp (-t) := by
    simp_rw [hp, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.exp_sum, Finset.sum_neg_distrib, gammaRootMap_sum y hy r hr]
    ring
  have hpow : t ^ N * (t ^ (θ - 1)) ^ (N + 1) = t ^ ((N + 1 : ℝ) * θ - 1) := by
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_natCast t N, ← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  have hres : (∏ j, ((∏ i : Fin N, (y.x j - r i.castSucc)) / topDeleteProduct y.x j) ^ (θ - 1)) =
      ∏ j, (d j) ^ (θ - 1) := by
    simp [d, residueWeights, rootPolynomial, gammaRootTuple, topDeleteProduct, Polynomial.eval_prod]
  rw [hprod, residueDensityReal, hres, gammaPDFReal, ite_eq_left ht.le]
  simp only [Real.one_rpow, one_mul]
  have hΓ : Real.Gamma ((N + 1 : ℝ) * θ) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hΓθ : Real.Gamma θ ≠ 0 := (Real.Gamma_pos_of_pos hθ).ne'
  have he : t ^ N * (t ^ (θ - 1)) ^ (N + 1) *
      (|(Matrix.vandermonde (fun i : Fin N => r i.castSucc)).det| /
        |(Matrix.vandermonde y.x).det|) * (Real.Gamma θ)⁻¹ ^ (N + 1) *
        (∏ j, (d j) ^ (θ - 1)) * Real.exp (-t) =
      t ^ ((N + 1 : ℝ) * θ - 1) *
        (|(Matrix.vandermonde (fun i : Fin N => r i.castSucc)).det| /
          |(Matrix.vandermonde y.x).det|) * (Real.Gamma θ)⁻¹ ^ (N + 1) *
        (∏ j, (d j) ^ (θ - 1)) * Real.exp (-t) := by rw [hpow]
  convert he using 1 <;> dsimp only [t] <;> simp only [inv_pow] <;>
    field_simp [hΓ, hΓθ]

end OV.Orbital
