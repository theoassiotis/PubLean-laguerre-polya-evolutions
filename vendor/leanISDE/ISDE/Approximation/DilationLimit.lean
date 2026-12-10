import ISDE.Approximation.PrefixDilation

/-! Uniformity in the dilation step of Proposition 2.43 and its combination
with the two prefix expressions of Theorem 2.39. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff BigOperators SchwartzMap Topology

namespace ISDE.Approximation

private theorem eventually_uniform_charFun_prefix_dilation {K : ℕ}
    (e : Equiv.Perm (Fin K)) {g : (Fin K → ℝ) → ℂ} (hg : Integrable g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : Fin (n + K) → ℝ,
      ‖(∫ z, (∏ i, charFun (rankOneEmbeddedBoundary (splinePrefix b (e i))) (z i)) * g z) -
        (∫ z, (∏ i, charFun (dilatedSplinePrefix b (e i)) (z i)) * g z)‖ < ε := by
  filter_upwards [eventually_uniform_tensor_splineFourier_dilation e hg (half_pos hε)] with n hn
  intro b
  let ν (i : Fin K) := rankOneSpline (splinePrefix b (e i))
  let μ := Measure.pi ν
  let f (i : Fin K) (z w : ℝ) := splineFourierFactor (n + (e i).val + 1) z w
  let f' (i : Fin K) (z w : ℝ) :=
    splineFourierFactor (n + (e i).val + 1) z (splineRankRatio n (e i) * w)
  let P (z w : Fin K → ℝ) : ℂ := ∏ i, f i (z i) (w i)
  let Q (z w : Fin K → ℝ) : ℂ := ∏ i, f' i (z i) (w i)
  have hP : Measurable (Function.uncurry P) := by
    unfold Function.uncurry P f splineFourierFactor
    fun_prop
  have hQ : Measurable (Function.uncurry Q) := by
    unfold Function.uncurry Q f' splineFourierFactor
    fun_prop
  have hnP (z w) : ‖P z w‖ ≤ 1 := by
    unfold P
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
      norm_splineFourierFactor_le_one _ _ _
  have hnQ (z w) : ‖Q z w‖ ≤ 1 := by
    unfold Q
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
      norm_splineFourierFactor_le_one _ _ _
  have hchar (i : Fin K) (z : ℝ) : charFun (rankOneEmbeddedBoundary (splinePrefix b (e i))) z =
      ∫ w, f i z w ∂ν i :=
    charFun_rankOneEmbeddedBoundary_eq_spline (by omega) _ _
  have hchar' (i : Fin K) (z : ℝ) : charFun (dilatedSplinePrefix b (e i)) z =
      ∫ w, f' i z w ∂ν i := by
    rw [dilatedSplinePrefix, charFun_map_mul, hchar]
    apply integral_congr_ae
    filter_upwards with w
    unfold f f' splineFourierFactor
    congr 4
    ring
  letI (i : Fin K) : IsProbabilityMeasure (ν i) := rankOneSpline_isProbabilityMeasure _
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi ν))
  have hprod (z : Fin K → ℝ) :
      (∏ i, charFun (rankOneEmbeddedBoundary (splinePrefix b (e i))) (z i)) =
        ∫ w, P z w ∂μ := by
    simp_rw [hchar]
    exact (integral_fintype_prod_eq_prod (fun i => f i (z i)) (μ := ν)).symm
  have hprod' (z : Fin K → ℝ) :
      (∏ i, charFun (dilatedSplinePrefix b (e i)) (z i)) =
        ∫ w, Q z w ∂μ := by
    simp_rw [hchar']
    exact (integral_fintype_prod_eq_prod (fun i => f' i (z i)) (μ := ν)).symm
  simp_rw [hprod, hprod']
  rw [integral_integral_mul_swap_of_bounded μ hP hnP hg,
    integral_integral_mul_swap_of_bounded μ hQ hnQ hg]
  have hi (R : (Fin K → ℝ) → (Fin K → ℝ) → ℂ)
      (hm : Measurable (Function.uncurry R)) (hR : ∀ z w, ‖R z w‖ ≤ 1) :
      Integrable (Function.uncurry (fun z w => R z w * g z)) (volume.prod μ) := by
    apply (hg.norm.mul_prod (integrable_const (1 : ℝ))).mono'
    · exact hm.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_fst (ν := μ))
    · exact Eventually.of_forall fun p => by
        simp only [Function.uncurry, norm_mul]
        calc
          _ ≤ 1 * ‖g p.1‖ := mul_le_mul_of_nonneg_right (hR _ _) (norm_nonneg _)
          _ = _ := by simp
  have hPi : Integrable (fun w => ∫ z, P z w * g z) μ := (hi P hP hnP).integral_prod_right
  have hQi : Integrable (fun w => ∫ z, Q z w * g z) μ := (hi Q hQ hnQ).integral_prod_right
  rw [← integral_sub hPi hQi]
  have hbound (w : Fin K → ℝ) :
      ‖(∫ z, P z w * g z) - (∫ z, Q z w * g z)‖ ≤ ε / 2 := by
    have hz (R : (Fin K → ℝ) → (Fin K → ℝ) → ℂ)
        (hm : Measurable (Function.uncurry R)) (hR : ∀ z w, ‖R z w‖ ≤ 1) :
        Integrable (fun z => R z w * g z) :=
      hg.bdd_mul (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun z => hR z w)
    rw [← integral_sub (hz P hP hnP) (hz Q hQ hnQ)]
    simp_rw [← sub_mul]
    exact (hn w).le
  have h := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hbound)
  exact (by simpa using h : _ ≤ ε / 2).trans_lt (half_lt_self hε)

/-- Uniform control of the difference between the prefix determinant
and the full-row boundary determinant in Proposition 2.43. -/
theorem eventually_uniform_splinePrefix_dilation (K : ℕ)
    (g : 𝓢(Fin K → ℝ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : Fin (n + K) → ℝ,
      ‖weakSplineDeterminant (fun i => rankOneEmbeddedBoundary (splinePrefix b i)) g -
        weakSplineDeterminant (fun _ => rankOneEmbeddedBoundary b) g‖ < ε := by
  let A := ‖fullDeterminantPrefactor K‖ * (K.factorial : ℝ)
  let δ := ε / (1 + A)
  have hA : 0 ≤ A := by positivity
  have hδ : 0 < δ := by positivity
  have hp (σ : Equiv.Perm (Fin K)) :=
    eventually_uniform_charFun_prefix_dilation σ.symm (integrable_determinantFourierWeight σ g) hδ
  filter_upwards [Filter.eventually_all.mpr hp] with n hn
  intro b
  rw [← weakSplineDeterminant_dilatedSplinePrefix b g, ← Complex.norm_real,
    Complex.ofReal_sub, weakSplineDeterminant_eq_fourier, weakSplineDeterminant_eq_fourier]
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  rw [norm_mul, norm_mul, Complex.norm_real, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (g := fun _ => δ) (fun σ _ => ?_))) (norm_nonneg _)).trans_lt ?_
  · rw [norm_mul]
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      exact Int.units_eq_one_or (Equiv.Perm.sign σ) |>.elim (fun h => by simp [h]) (fun h => by simp [h])
    rw [hsign, one_mul]
    exact (hn σ b).le
  · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← mul_assoc]
    change A * δ < ε
    calc
      A * δ < (1 + A) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε := by unfold δ; field_simp

/-- The uniform estimate of §2.6 in its normalized distributional
form. The two scalar families give the finite and boundary expressions. -/
theorem eventually_uniform_boundary_splineDeterminant (K : ℕ)
    {g : (Fin K → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : Fin (n + K) → ℝ,
      ‖weakSplineDeterminant (fun _ => rankOneEmbeddedBoundary b) (vandermondeTest hg hs) -
        weakSplineDeterminant (fun i => rankOneSpline (splinePrefix b i))
          (vandermondeTest hg hs)‖ < ε := by
  filter_upwards [eventually_uniform_splinePrefixDeterminant K hg hs (half_pos hε),
    eventually_uniform_splinePrefix_dilation K (vandermondeTest hg hs) (half_pos hε)] with n h₁ h₂
  intro b
  have h := norm_sub_le_norm_sub_add_norm_sub
    (weakSplineDeterminant (fun _ => rankOneEmbeddedBoundary b) (vandermondeTest hg hs))
    (weakSplineDeterminant (fun i => rankOneEmbeddedBoundary (splinePrefix b i)) (vandermondeTest hg hs))
    (weakSplineDeterminant (fun i => rankOneSpline (splinePrefix b i)) (vandermondeTest hg hs))
  have hd := h₂ b
  rw [norm_sub_rev] at hd
  exact h.trans_lt (by linarith [h₁ b])

end ISDE.Approximation
