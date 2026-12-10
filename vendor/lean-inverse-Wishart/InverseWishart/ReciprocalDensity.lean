module

public import InverseWishart.ReciprocalChamber
public import InverseWishart.FiniteKernelDraft

/-! The two normalized eigenvalue densities in Section 4 under reciprocal reversal.
The Vandermonde calculation adapts Random Entire's `OV.VandermondeBound`
and `OV.ReciprocalProducts`. -/

@[expose] public section

open scoped ENNReal BigOperators
open MeasureTheory Matrix Finset Set

namespace InverseWishart

private theorem prod_endpoints {A : Type*} [CommMonoid A] {N : ℕ} (g : Fin N → A) :
    (∏ p ∈ indexPairs N, (g p.1 * g p.2)) = ∏ i, g i ^ (N - 1) := by
  classical
  have hsplit (i j : Fin N) :
      (if i < j then g i * g j else 1) =
        (if i < j then g i else 1) * (if i < j then g j else 1) := by
    split_ifs <;> simp
  unfold indexPairs
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  conv_lhs => arg 2; rw [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hgt : (univ.filter (fun j : Fin N => i < j)) = Finset.Ioi i := by ext j; simp
  have hlt : (univ.filter (fun j : Fin N => j < i)) = Finset.Iio i := by ext j; simp
  rw [← Finset.prod_filter, ← Finset.prod_filter, hgt, hlt,
    Finset.prod_const, Finset.prod_const, ← pow_add, Fin.card_Ioi, Fin.card_Iio]
  congr 1
  have := i.isLt
  omega

private theorem abs_det_vandermonde {N : ℕ} (x : Fin N → ℝ) :
    |(Matrix.vandermonde x).det| = ∏ p ∈ indexPairs N, |x p.1 - x p.2| := by
  rw [Matrix.det_vandermonde, Finset.abs_prod]
  simp_rw [Finset.abs_prod]
  unfold indexPairs
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  have he : (Finset.univ.filter (fun j : Fin N => i < j)) = Finset.Ioi i := by ext j; simp
  rw [← Finset.prod_filter, he]
  exact Finset.prod_congr rfl (fun j _ => abs_sub_comm _ _)

theorem abs_vandermonde_eq_abs_det {N : ℕ} (x : Fin N → ℝ) :
    |vandermonde x| = |(Matrix.vandermonde x).det| := by
  rw [vandermonde, Finset.abs_prod, abs_det_vandermonde]

private theorem abs_div_sub_div {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    |c / x - c / y| = c * |y - x| / (x * y) := by
  have h : c / x - c / y = c * (y - x) / (x * y) := by
    field_simp
  rw [h, abs_div, abs_mul, abs_of_pos hc, abs_of_pos (mul_pos hx hy)]

theorem abs_vandermonde_reciprocalReverse {N : ℕ} {c : ℝ} (hc : 0 < c)
    (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) :
    |vandermonde (reciprocalReverse c x)| =
      c ^ (indexPairs N).card * |vandermonde x| / ∏ i, x i ^ (N - 1) := by
  have hm : Matrix.vandermonde (reciprocalReverse c x) =
      (Matrix.vandermonde (fun i => c / x i)).submatrix Fin.revPerm (Equiv.refl _) := by
    ext i j
    rfl
  rw [abs_vandermonde_eq_abs_det, hm, Matrix.abs_det_submatrix_equiv_equiv,
    abs_det_vandermonde, vandermonde, Finset.abs_prod]
  change (∏ p ∈ indexPairs N, |c / x p.1 - c / x p.2|) = _
  have hp (p : Fin N × Fin N) :
      |c / x p.1 - c / x p.2| = c * |x p.1 - x p.2| / (x p.1 * x p.2) := by
    rw [abs_div_sub_div hc (hx _) (hx _), abs_sub_comm]
  simp_rw [hp]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, prod_endpoints]

private theorem transformed_weight {N : ℕ} (ν : ℝ) (hN : 0 < N)
    (x : ℝ) (hx : 0 < x) :
    laguerreWeight ν (2 / x) * ((x ^ 2)⁻¹) / (x ^ (N - 1)) ^ 2 =
      Real.rpow 2 ν * inverseLaguerreWeight ν N x := by
  unfold laguerreWeight inverseLaguerreWeight
  change (2 / x) ^ ν * Real.exp (-(2 / x)) * ((x ^ 2)⁻¹) / (x ^ (N - 1)) ^ 2 =
      (2 : ℝ)^ν * (x ^ (-ν - 2 * (N : ℝ)) * Real.exp (-2 / x))
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le, ← neg_div]
  simp only [div_eq_mul_inv]
  have he : (x ^ (N - 1)) ^ 2 = x ^ ((N - 1) * 2) := (pow_mul _ _ _).symm
  rw [he, ← Real.rpow_natCast x ((N - 1) * 2), ← Real.rpow_natCast x 2]
  simp_rw [← Real.rpow_neg hx.le]
  calc
    _ = 2 ^ ν * ((x ^ (-ν : ℝ) * x ^ (-(2 : ℝ))) *
        x ^ (-(((N - 1) * 2 : ℕ) : ℝ))) * Real.exp (-2 * x⁻¹) := by ring_nf
    _ = _ := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      have hExp : -ν + -(2 : ℝ) + -(((N - 1) * 2 : ℕ) : ℝ) =
          -ν - 2 * (N : ℝ) := by
        push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN.ne')]
        ring
      rw [hExp]
      ring

private theorem transformed_density (ν : ℝ) {N : ℕ} (hN : 0 < N)
    (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) :
    (2 ^ N * ∏ i, ((x i)^2)⁻¹) *
        (vandermonde (reciprocalReverse 2 x)^2 *
          ∏ i, laguerreWeight ν (reciprocalReverse 2 x i)) =
      (2 ^ N * (2 ^ (indexPairs N).card)^2 * (Real.rpow 2 ν)^N) *
        (vandermonde x ^ 2 * ∏ i, inverseLaguerreWeight ν N (x i)) := by
  have hw : (∏ i, laguerreWeight ν (reciprocalReverse 2 x i)) =
      ∏ i, laguerreWeight ν (2 / x i) := by
    exact Equiv.prod_comp Fin.revPerm (fun i => laguerreWeight ν (2 / x i))
  have hv : vandermonde (reciprocalReverse 2 x)^2 =
      ((2 ^ (indexPairs N).card * |vandermonde x| / ∏ i, x i ^ (N - 1)) : ℝ)^2 := by
    rw [← abs_vandermonde_reciprocalReverse (by norm_num : (0 : ℝ) < 2) x hx, sq_abs]
  rw [hv, hw, div_pow, mul_pow, sq_abs, ← Finset.prod_pow]
  calc
    _ = (2 ^ N * (2 ^ (indexPairs N).card)^2 * vandermonde x ^ 2) *
      (((∏ i, laguerreWeight ν (2 / x i)) * ∏ i, ((x i)^2)⁻¹) /
        ∏ i, (x i ^ (N - 1)) ^ 2) := by ring
    _ = _ := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      simp_rw [transformed_weight ν hN _ (hx _)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring

private noncomputable def laguerreDensity (ν : ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (vandermonde x ^ 2 * ∏ i, laguerreWeight ν (x i))

private noncomputable def inverseLaguerreDensity (ν : ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (vandermonde x ^ 2 * ∏ i, inverseLaguerreWeight ν N (x i))

private theorem measurable_vandermonde (N : ℕ) : Measurable (@vandermonde N) := by
  unfold vandermonde
  fun_prop

private theorem measurable_laguerreDensity (ν : ℝ) (N : ℕ) : Measurable (laguerreDensity ν N) := by
  apply Measurable.ennreal_ofReal
  refine ((measurable_vandermonde N).pow_const 2).mul (Finset.measurable_prod _ fun i _ => ?_)
  change Measurable (fun x : Fin N → ℝ => (x i) ^ ν * Real.exp (-x i))
  exact ((measurable_pi_apply i).pow_const ν).mul (by fun_prop)

private theorem measurable_inverseLaguerreDensity (ν : ℝ) (N : ℕ) :
    Measurable (inverseLaguerreDensity ν N) := by
  apply Measurable.ennreal_ofReal
  refine ((measurable_vandermonde N).pow_const 2).mul (Finset.measurable_prod _ fun i _ => ?_)
  change Measurable (fun x : Fin N → ℝ => (x i) ^ (-ν - 2 * (N : ℝ)) * Real.exp (-2 / x i))
  exact ((measurable_pi_apply i).pow_const _).mul (by fun_prop)

private noncomputable def reciprocalMassFactor (ν : ℝ) (N : ℕ) : ℝ :=
  2 ^ N * (2 ^ (indexPairs N).card)^2 * (Real.rpow 2 ν)^N

private theorem reciprocalMassFactor_pos (ν : ℝ) (N : ℕ) :
    0 < reciprocalMassFactor ν N := by
  unfold reciprocalMassFactor
  have htwo : (0 : ℝ) < 2 := by norm_num
  exact mul_pos (mul_pos (pow_pos htwo _) (pow_pos (pow_pos htwo _) _))
    (pow_pos (Real.rpow_pos_of_pos htwo _) _)

private theorem map_laguerre_raw (ν : ℝ) {N : ℕ} (hN : 0 < N) :
    ((volume.restrict (positiveChamber N)).withDensity (laguerreDensity ν N)).map
        (reciprocalReverse 2) =
      ENNReal.ofReal (reciprocalMassFactor ν N) •
        ((volume.restrict (positiveChamber N)).withDensity (inverseLaguerreDensity ν N)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm := measurable_reciprocalReverse N 2
  have hfm : Measurable (fun x : Fin N → ℝ => f (reciprocalReverse 2 x)) := hf.comp hm
  rw [lintegral_map hf hm,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_laguerreDensity ν N) hfm,
    lintegral_reciprocalReverse N (by norm_num : (0 : ℝ) < 2),
    lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_inverseLaguerreDensity ν N) hf]
  simp only [Pi.mul_apply, smul_eq_mul]
  have hfi : Measurable (fun x : Fin N → ℝ => inverseLaguerreDensity ν N x * f x) :=
    (measurable_inverseLaguerreDensity ν N).mul hf
  rw [← lintegral_const_mul _ hfi]
  refine lintegral_congr_ae ((ae_restrict_iff' (measurableSet_positiveChamber N)).mpr ?_)
  filter_upwards with x hx
  rw [reciprocalReverse_involutive (by norm_num : (2 : ℝ) ≠ 0) x]
  unfold laguerreDensity inverseLaguerreDensity reciprocalMassFactor
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), transformed_density ν hN x hx.2,
    ENNReal.ofReal_mul (by exact (reciprocalMassFactor_pos ν N).le), mul_assoc]

theorem normalize_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) :
    (normalize μ).map f = normalize (μ.map f) := by
  unfold normalize
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_apply hf MeasurableSet.univ, preimage_univ]

theorem normalize_smul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {d : ℝ≥0∞} (h0 : d ≠ 0) (ht : d ≠ ⊤) :
    normalize (d • μ) = normalize μ := by
  unfold normalize
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.mul_inv (Or.inl h0) (Or.inl ht), smul_smul]
  congr 1
  rw [mul_right_comm, ENNReal.inv_mul_cancel h0 ht, one_mul]

/-- The eigenvalue-density transport in Section 4 with the exact scale 2. -/
theorem laguerreEigenvalueLaw_map_reciprocalReverse (ν : ℝ) {N : ℕ} (hN : 0 < N) :
    (laguerreEigenvalueLaw ν N).map (reciprocalReverse 2) = inverseLaguerreEigenvalueLaw ν N := by
  unfold laguerreEigenvalueLaw inverseLaguerreEigenvalueLaw
  change (normalize ((volume.restrict (positiveChamber N)).withDensity (laguerreDensity ν N))).map
    (reciprocalReverse 2) =
      normalize ((volume.restrict (positiveChamber N)).withDensity (inverseLaguerreDensity ν N))
  rw [normalize_map _ (measurable_reciprocalReverse N 2), map_laguerre_raw ν hN,
    normalize_smul _ (ENNReal.ofReal_pos.mpr (reciprocalMassFactor_pos ν N)).ne'
      ENNReal.ofReal_ne_top]

/-- Scaling the inverse-Laguerre law gives the ordered reciprocal image at scale (2/N). -/
theorem scaledFiniteEigenvalueLaw_eq_map (ν : ℝ) {N : ℕ} (hN : 0 < N) :
    Draft.scaledFiniteEigenvalueLaw ν N =
      (laguerreEigenvalueLaw ν N).map (reciprocalReverse (2 / (N : ℝ))) := by
  have hmeas : Measurable (fun (x : Fin N → ℝ) (i : Fin N) => x i / (N : ℝ)) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).div_const _
  rw [Draft.scaledFiniteEigenvalueLaw, ← laguerreEigenvalueLaw_map_reciprocalReverse ν hN,
    Measure.map_map hmeas (measurable_reciprocalReverse N 2)]
  congr 1
  funext x i
  change (2 : ℝ) / x i.rev / (N : ℝ) = (2 / (N : ℝ)) / x i.rev
  simp only [div_eq_mul_inv, mul_right_comm]

theorem matrix_det_vandermonde_sq {N : ℕ} (x : Fin N → ℝ) :
    (Matrix.vandermonde x).det ^ 2 = InverseWishart.vandermonde x ^ 2 := by
  rw [Matrix.det_vandermonde, InverseWishart.vandermonde, indexPairs, ← Finset.prod_pow,
    ← Finset.prod_pow]
  simp_rw [← Finset.prod_pow, Finset.prod_filter]
  rw [← Finset.univ_product_univ, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  apply Finset.prod_congr (by ext j; simp)
  intro j _
  ring

end InverseWishart
