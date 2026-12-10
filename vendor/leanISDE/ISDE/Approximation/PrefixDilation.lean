import ISDE.Approximation.FourierDeterminantRows
import ISDE.Approximation.SplineDeterminantLimit
import ISDE.Approximation.TensorFourier
import ISDE.Approximation.TupleFourier
import Mathlib.Algebra.BigOperators.Intervals

/-! The rank-dependent dilations and triangular determinant operation from
Proposition 2.43 of arXiv:2408.00717v2. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators SchwartzMap Topology

namespace ISDE.Approximation

/-- Dilate the embedded law of a prefix so that its divisor is the full rank. -/
noncomputable def dilatedSplinePrefix {n K : ℕ} (b : Fin (n + K) → ℝ) (i : Fin K) : Measure ℝ :=
  (rankOneEmbeddedBoundary (splinePrefix b i)).map (fun x => splineRankRatio n i * x)

instance dilatedSplinePrefix_isProbabilityMeasure {n K : ℕ}
    (b : Fin (n + K) → ℝ) (i : Fin K) :
    IsProbabilityMeasure (dilatedSplinePrefix b i) :=
  Measure.isProbabilityMeasure_map_iff (by fun_prop) |>.2 inferInstance

private theorem prod_finSuffix_eq_prod_Ico {M : Type*} [CommMonoid M]
    {n K : ℕ} (i : Fin K) (f : ℕ → M) :
    (∏ j > i, f (n + j.val)) = ∏ j ∈ Finset.Ico (n + i.val + 1) (n + K), f j := by
  refine Finset.prod_bij (fun j _ => n + j.val) ?_ ?_ ?_ ?_
  · intro j hj
    have h := Finset.mem_Ioi.mp hj
    rw [Fin.lt_def] at h
    exact Finset.mem_Ico.mpr ⟨by omega, by have := j.isLt; omega⟩
  · intro j _ k _ h
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨hj₀, hj₁⟩ := Finset.mem_Ico.mp hj
    let k : Fin K := ⟨j - n, by omega⟩
    refine ⟨k, Finset.mem_Ioi.mpr ?_, ?_⟩
    · change i.val < j - n
      omega
    · change n + (j - n) = j
      omega
  · exact fun _ _ => rfl

private noncomputable def linearKnotFactor (z a : ℝ) : ℂ :=
  1 - ((z * a : ℝ) : ℂ) * Complex.I

private theorem linearKnotFactor_ne_zero (z a : ℝ) : linearKnotFactor z a ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simpa [linearKnotFactor] using hr

/-- The full rank characteristic function times the omitted linear factors
equals the dilated prefix characteristic function. -/
private theorem charFun_dilatedSplinePrefix {n K : ℕ} (b : Fin (n + K) → ℝ) (i : Fin K) (z : ℝ) :
    charFun (dilatedSplinePrefix b i) z =
      (∏ j > i, linearKnotFactor z (b (Fin.natAdd n j) / (n + K : ℝ))) *
        charFun (rankOneEmbeddedBoundary b) z := by
  let r (j : ℕ) : ℝ := if h : j < n + K then b ⟨j, h⟩ / (n + K : ℝ) else 0
  let L (j : ℕ) : ℂ := linearKnotFactor z (r j)
  have hN : n + i.val + 1 ≤ n + K := by have := i.isLt; omega
  have hscale (j : Fin (n + i.val + 1)) :
      splineRankRatio n i * z * (splinePrefix b i j / (↑(n + i.val + 1) : ℝ)) = z * r j := by
    have hlt : j.val < n + K := j.isLt.trans_le hN
    have hpos : (0 : ℝ) < (n : ℝ) + i.val + 1 := by positivity
    have hpos' : (0 : ℝ) < (n : ℝ) + K := by
      have : 0 < K := Nat.zero_lt_of_lt i.isLt
      positivity
    simp only [r, dif_pos hlt, splinePrefix, splineRankRatio, Nat.cast_add, Nat.cast_one]
    field_simp
  have hpre : charFun (dilatedSplinePrefix b i) z =
      ∏ j ∈ Finset.range (n + i.val + 1), (L j)⁻¹ := by
    rw [dilatedSplinePrefix, charFun_map_mul, charFun_rankOneEmbeddedBoundary_product,
      ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun j _ => by rw [hscale]; rfl
  have hfull : charFun (rankOneEmbeddedBoundary b) z =
      ∏ j ∈ Finset.range (n + K), (L j)⁻¹ := by
    rw [charFun_rankOneEmbeddedBoundary_product, ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun j _ => by
      simp [L, r, dif_pos j.isLt, linearKnotFactor, Nat.cast_add]
  have htail : (∏ j > i, linearKnotFactor z (b (Fin.natAdd n j) / (n + K : ℝ))) =
      ∏ j ∈ Finset.Ico (n + i.val + 1) (n + K), L j := by
    rw [← prod_finSuffix_eq_prod_Ico i]
    exact Finset.prod_congr rfl fun j _ => by
      have hlt : n + j.val < n + K := by have := j.isLt; omega
      simp only [L, r, dif_pos hlt]
      rfl
  rw [hpre, hfull, htail, ← Finset.prod_range_mul_prod_Ico _ hN, ← mul_assoc, mul_comm
    (∏ j ∈ Finset.Ico (n + i.val + 1) (n + K), L j), mul_assoc]
  conv_rhs =>
    enter [2]
    rw [← Finset.prod_mul_distrib]
  simp only [mul_inv_cancel₀ (linearKnotFactor_ne_zero _ _), Finset.prod_const_one, mul_one, L]

/-- The tilted prefix rows and repeated full row give the same determinant
pairing, with the common full-row transform factored from each column. -/
theorem weakSplineDeterminant_dilatedSplinePrefix {n K : ℕ} (b : Fin (n + K) → ℝ)
    (g : 𝓢(Fin K → ℝ, ℝ)) :
    weakSplineDeterminant (dilatedSplinePrefix b) g =
      weakSplineDeterminant (fun _ => rankOneEmbeddedBoundary b) g := by
  apply Complex.ofReal_injective
  rw [weakSplineDeterminant_eq_integral_fourierMatrix,
    weakSplineDeterminant_eq_integral_fourierMatrix]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  congr 1
  let a (l : Fin K) : ℂ := -(b (Fin.natAdd n l) / (n + K : ℝ) : ℝ)
  have h := det_prefixFourier_factors a (fun j => Complex.I * (z j : ℂ))
    (fun j => charFun (rankOneEmbeddedBoundary b) (z j))
  have hf (l j : Fin K) :
      1 + a l * (Complex.I * (z j : ℂ)) =
        linearKnotFactor (z j) (b (Fin.natAdd n l) / (n + K : ℝ)) := by
    unfold a linearKnotFactor
    push_cast
    ring
  simp only [splineFourierMatrix, charFun_dilatedSplinePrefix, hf, mul_assoc] at h ⊢
  exact h

end ISDE.Approximation
