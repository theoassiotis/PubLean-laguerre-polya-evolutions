module

public import OV.HuaRootChart
public import OV.HuaPickrellPowers

/-! # Complex product identity for the real Hua coordinate change -/

@[expose] public section

open Polynomial Finset

namespace OV.Orbital

noncomputable def huaLinearFactor (t : ℝ) : ℂ := 1 + Complex.I * (t : ℂ)

theorem huaLinearFactor_ne_zero (t : ℝ) : huaLinearFactor t ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp [huaLinearFactor] at he

theorem I_mul_huaLinearFactor (t : ℝ) : Complex.I * huaLinearFactor t = Complex.I - (t : ℂ) := by
  simp [huaLinearFactor, mul_add, ← mul_assoc, sub_eq_add_neg]

theorem bordered_complex_product {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (η : ℝ)
    (y : Tuple (N + 1)) (hpoly : borderedPolynomial x ξ η = rootPolynomial y) :
    (∏ j, huaLinearFactor (y.x j)) =
      (1 + Complex.I * (η : ℂ)) * (∏ i, huaLinearFactor (x.x i)) +
        ∑ i, (ξ i : ℂ) * ∏ k ∈ univ.erase i, huaLinearFactor (x.x k) := by
  have he := congrArg (fun p : ℝ[X] => aeval (Complex.I : ℂ) p) hpoly
  simp only [borderedPolynomial, residuePolynomial, rootPolynomial, coordinateDeletePolynomial,
    map_sub, map_mul, map_prod, map_sum, aeval_X, aeval_C] at he
  change (Complex.I - (η : ℂ)) * (∏ i, (Complex.I - (x.x i : ℂ))) -
    (∑ i, (ξ i : ℂ) * ∏ k ∈ univ.erase i, (Complex.I - (x.x k : ℂ))) =
      (∏ j, (Complex.I - (y.x j : ℂ))) at he
  have ht : (∏ j, (Complex.I - (y.x j : ℂ))) = Complex.I ^ (N + 1) * ∏ j, huaLinearFactor (y.x j) := by
    simp_rw [← I_mul_huaLinearFactor, Finset.prod_mul_distrib, Finset.prod_const,
      card_univ, Fintype.card_fin]
  have hx : (∏ i, (Complex.I - (x.x i : ℂ))) = Complex.I ^ N * ∏ i, huaLinearFactor (x.x i) := by
    simp_rw [← I_mul_huaLinearFactor, Finset.prod_mul_distrib, Finset.prod_const,
      card_univ, Fintype.card_fin]
  have hd (i : Fin N) : (∏ k ∈ univ.erase i, (Complex.I - (x.x k : ℂ))) =
      Complex.I ^ N * (-Complex.I) * ∏ k ∈ univ.erase i, huaLinearFactor (x.x k) := by
    have hN : 1 ≤ N := by have := i.isLt; omega
    have hp : Complex.I ^ (N - 1) = Complex.I ^ N * (-Complex.I) := by
      calc
        _ = Complex.I ^ (N - 1) * (Complex.I * (-Complex.I)) := by simp
        _ = _ := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]
    simp_rw [← I_mul_huaLinearFactor, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), card_univ, Fintype.card_fin, hp]
  rw [ht, hx] at he
  simp_rw [hd] at he
  have hs : (∑ i, (ξ i : ℂ) * (Complex.I ^ N * -Complex.I *
      ∏ k ∈ univ.erase i, huaLinearFactor (x.x k))) =
      Complex.I ^ N * -Complex.I * ∑ i, (ξ i : ℂ) * ∏ k ∈ univ.erase i, huaLinearFactor (x.x k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs, pow_succ] at he
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero N Complex.I_ne_zero) Complex.I_ne_zero)
  calc
    _ = (Complex.I - (η : ℂ)) * (Complex.I ^ N * ∏ i, huaLinearFactor (x.x i)) -
        Complex.I ^ N * -Complex.I * ∑ i, (ξ i : ℂ) * ∏ k ∈ univ.erase i, huaLinearFactor (x.x k) := he.symm
    _ = _ := by
      ring_nf
      simp [Complex.I_sq, sub_eq_add_neg]

theorem div_huaLinearFactor (ξ t : ℝ) :
    (ξ : ℂ) / huaLinearFactor t = ((ξ / (1 + t^2) : ℝ) : ℂ) -
      Complex.I * ((t * (ξ / (1 + t^2)) : ℝ) : ℂ) := by
  apply (div_eq_iff (huaLinearFactor_ne_zero t)).mpr
  have hn : (1 + (t : ℂ)^2) ≠ 0 := by
    exact_mod_cast (show (1 + t^2 : ℝ) ≠ 0 by positivity)
  push_cast
  unfold huaLinearFactor
  field_simp [hn]
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

/-- Exact factorization at i, before taking logs or arguments. -/
theorem huaRootMap_complex_product {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    (∏ j, huaLinearFactor (y j)) = (∏ i, huaLinearFactor (x.x i)) *
      (((1 + ∑ i : Fin N, huaRootMap x y i.castSucc : ℝ) : ℂ) +
        Complex.I * (huaRootMap x y (Fin.last N) : ℂ)) := by
  let z := upperGapTuple x y hy
  have hr := reverseRootMap_of_tuple x z
  change reverseRootMap x y = _ at hr
  have hp := bordered_complex_product x (reverseResidues x z) (traceIncrement x z) z
    (borderedPolynomial_reverseResidues x hx.injective z)
  have he (i : Fin N) : (reverseResidues x z i : ℂ) *
      (∏ k ∈ univ.erase i, huaLinearFactor (x.x k)) =
      (∏ k, huaLinearFactor (x.x k)) * ((reverseResidues x z i : ℂ) / huaLinearFactor (x.x i)) := by
    rw [← Finset.mul_prod_erase univ (fun k => huaLinearFactor (x.x k)) (Finset.mem_univ i)]
    field_simp [huaLinearFactor_ne_zero (x.x i)]
  simp_rw [he, div_huaLinearFactor] at hp
  rw [← Finset.mul_sum] at hp
  change (∏ j, huaLinearFactor (y j)) = _ at hp
  rw [hp]
  simp only [huaRootMap, hr, Fin.snoc_castSucc, Fin.snoc_last]
  push_cast
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end OV.Orbital
