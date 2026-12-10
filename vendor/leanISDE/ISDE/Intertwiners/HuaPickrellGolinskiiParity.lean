import ISDE.Intertwiners.HuaPickrellGolinskii

/-! The cosine and sine sectors in Golinskii's formulas (6a,b) for a
single singularity. Clearing the centered Laurent powers gives a finite
orthogonal polynomial basis through which the two top coefficients are bounded.

Source: https://arar.sci.am/Content/380365/2.pdf#page=6. -/

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators

namespace ISDE

private def parityCirclePoint (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private theorem parityCirclePoint_ne_zero (θ : ℝ) : parityCirclePoint θ ≠ 0 :=
  Complex.exp_ne_zero _

private theorem parityCirclePoint_neg (θ : ℝ) : parityCirclePoint (-θ) = (parityCirclePoint θ)⁻¹ := by
  unfold parityCirclePoint
  rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]

private theorem parityCirclePoint_cos (θ : ℝ) :
    parityCirclePoint θ ^ 2 + 1 = 2 * parityCirclePoint θ * (Real.cos θ : ℂ) := by
  let z := parityCirclePoint θ
  have hz : z + z⁻¹ = 2 * (Real.cos θ : ℂ) := by
    change parityCirclePoint θ + (parityCirclePoint θ)⁻¹ = _
    rw [← parityCirclePoint_neg, parityCirclePoint, parityCirclePoint,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  calc
    _ = z * (z + z⁻¹) := by rw [mul_add, mul_inv_cancel₀ (parityCirclePoint_ne_zero θ), pow_two]
    _ = _ := by rw [hz]; change z * (2 * _) = 2 * z * _; ring

private theorem parityCirclePoint_sin (θ : ℝ) :
    parityCirclePoint θ ^ 2 - 1 = (2 * Complex.I) * parityCirclePoint θ * (Real.sin θ : ℂ) := by
  let z := parityCirclePoint θ
  have hz : z - z⁻¹ = (2 * Complex.I) * (Real.sin θ : ℂ) := by
    change parityCirclePoint θ - (parityCirclePoint θ)⁻¹ = _
    rw [← parityCirclePoint_neg, parityCirclePoint, parityCirclePoint,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  calc
    _ = z * (z - z⁻¹) := by rw [mul_sub, mul_inv_cancel₀ (parityCirclePoint_ne_zero θ), pow_two]
    _ = _ := by rw [hz]; change z * (_ * _) = _ * z * _; ring

private def cosineLift (d : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (d + 1), C (p.coeff j / 2 ^ j) * X ^ (d - j) * (X ^ 2 + 1) ^ j

private theorem cosineLift_natDegree_le (d : ℕ) (p : ℂ[X]) :
    (cosineLift d p).natDegree ≤ 2 * d := by
  unfold cosineLift
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' : j ≤ d := by simpa using Finset.mem_range.mp hj
  have hquad : (X ^ 2 + 1 : ℂ[X]).natDegree ≤ 2 := by
    calc
      _ ≤ max (X ^ 2 : ℂ[X]).natDegree (1 : ℂ[X]).natDegree := natDegree_add_le _ _
      _ ≤ 2 := by simp
  calc
    _ ≤ ((C (p.coeff j / 2 ^ j) : ℂ[X]) * X ^ (d - j)).natDegree +
        (((X ^ 2 + 1 : ℂ[X]) ^ j)).natDegree := natDegree_mul_le
    _ ≤ (d - j) + j * 2 := by
      apply add_le_add
      · exact natDegree_mul_le.trans (by simp)
      · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hquad)
    _ ≤ _ := by omega

private theorem cosineLift_eval (d : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ d) (θ : ℝ) :
    (cosineLift d p).eval (parityCirclePoint θ) =
      parityCirclePoint θ ^ d * p.eval (Real.cos θ : ℂ) := by
  rw [eval_eq_sum_range' (show p.natDegree < d + 1 by omega), Finset.mul_sum]
  simp only [cosineLift, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X, eval_add, eval_one]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ d := by simpa using Finset.mem_range.mp hj
  let z := parityCirclePoint θ
  rw [parityCirclePoint_cos θ, mul_pow, mul_pow]
  change p.coeff j / 2 ^ j * z ^ (d - j) * ((2 ^ j * z ^ j) * (Real.cos θ : ℂ) ^ j) = _
  calc
    _ = (p.coeff j / 2 ^ j * 2 ^ j) * (z ^ (d - j) * z ^ j) * (Real.cos θ : ℂ) ^ j := by ring
    _ = _ := by
      rw [div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero), ← pow_add, Nat.sub_add_cancel hj']
      ring

private def sineLift (d : ℕ) (p : ℂ[X]) : ℂ[X] :=
  C ((2 * Complex.I)⁻¹) * (X ^ 2 - 1) * cosineLift d p

private theorem sineLift_natDegree_le (d : ℕ) (p : ℂ[X]) :
    (sineLift d p).natDegree ≤ 2 * (d + 1) := by
  unfold sineLift
  have ht : (X ^ 2 - 1 : ℂ[X]).natDegree ≤ 2 := by
    calc
      _ ≤ max (X ^ 2 : ℂ[X]).natDegree (1 : ℂ[X]).natDegree := natDegree_sub_le _ _
      _ ≤ 2 := by simp
  have h₁ : (C ((2 * Complex.I)⁻¹) * (X ^ 2 - 1) : ℂ[X]).natDegree ≤ 2 :=
    natDegree_mul_le.trans (by simpa only [natDegree_C, zero_add] using ht)
  calc
    _ ≤ (C ((2 * Complex.I)⁻¹) * (X ^ 2 - 1) : ℂ[X]).natDegree + (cosineLift d p).natDegree :=
      natDegree_mul_le
    _ ≤ 2 * (d + 1) := by simpa [Nat.mul_succ, add_comm] using add_le_add h₁ (cosineLift_natDegree_le d p)

private theorem sineLift_eval (d : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ d) (θ : ℝ) :
    (sineLift d p).eval (parityCirclePoint θ) =
      parityCirclePoint θ ^ (d + 1) * ((Real.sin θ : ℂ) * p.eval (Real.cos θ : ℂ)) := by
  simp only [sineLift, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one,
    cosineLift_eval d p hp θ]
  rw [parityCirclePoint_sin θ, pow_succ]
  have hI : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  let z := parityCirclePoint θ
  change (2 * Complex.I)⁻¹ * ((2 * Complex.I) * z * (Real.sin θ : ℂ)) *
    (z ^ d * p.eval (Real.cos θ : ℂ)) = _
  calc
    _ = ((2 * Complex.I)⁻¹ * (2 * Complex.I)) *
        (z ^ d * z * ((Real.sin θ : ℂ) * p.eval (Real.cos θ : ℂ))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hI, one_mul]

private theorem natDegree_map_real_le (p : ℝ[X]) (j : ℕ) (hp : p.degree = (j : WithBot ℕ)) :
    (p.map Complex.ofRealHom).natDegree ≤ j := by
  apply natDegree_le_iff_degree_le.mpr
  rw [degree_map_eq_of_injective Complex.ofReal_injective, hp]

private def parityOrder : ℕ ⊕ ℕ → ℕ := Sum.elim id Nat.succ

private def parityFunction (J K : ℕ → ℝ[X]) (i : ℕ ⊕ ℕ) (θ : ℝ) : ℝ :=
  i.elim (fun j => (J j).eval (Real.cos θ)) (fun j => Real.sin θ * (K j).eval (Real.cos θ))

private def parityMode (J K : ℕ → ℝ[X]) (c : ℕ) (i : ℕ ⊕ ℕ) : ℂ[X] :=
  X ^ (c - parityOrder i) * i.elim
    (fun j => cosineLift j ((J j).map Complex.ofRealHom))
    (fun j => sineLift j ((K j).map Complex.ofRealHom))

private theorem parityMode_natDegree_le (J K : ℕ → ℝ[X]) (c : ℕ) (i : ℕ ⊕ ℕ)
    (hi : parityOrder i ≤ c) :
    (parityMode J K c i).natDegree ≤ c + parityOrder i := by
  unfold parityMode
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have h : (i.elim (fun j => cosineLift j ((J j).map Complex.ofRealHom))
      (fun j => sineLift j ((K j).map Complex.ofRealHom))).natDegree ≤ 2 * parityOrder i := by
    cases i with
    | inl j => exact cosineLift_natDegree_le _ _
    | inr j => exact sineLift_natDegree_le _ _
  omega

private theorem parityMode_eval (J K : ℕ → ℝ[X])
    (hJ : ∀ j, (J j).degree = (j : WithBot ℕ)) (hK : ∀ j, (K j).degree = (j : WithBot ℕ))
    (c : ℕ) (i : ℕ ⊕ ℕ) (hi : parityOrder i ≤ c) (θ : ℝ) :
    (parityMode J K c i).eval (parityCirclePoint θ) =
      parityCirclePoint θ ^ c * (parityFunction J K i θ : ℂ) := by
  cases i with
  | inl j =>
    simp only [parityMode, parityOrder, parityFunction, Sum.elim_inl, id_eq, eval_mul, eval_pow, eval_X,
      cosineLift_eval j _ (natDegree_map_real_le (J j) j (hJ j)) θ]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (show j ≤ c from hi), eval_map]
    exact congrArg (fun x => parityCirclePoint θ ^ c * x)
      (eval₂_at_apply (p := J j) Complex.ofRealHom (Real.cos θ))
  | inr j =>
    simp only [parityMode, parityOrder, parityFunction, Sum.elim_inr, eval_mul, eval_pow, eval_X,
      sineLift_eval j _ (natDegree_map_real_le (K j) j (hK j)) θ]
    simp only [Nat.succ_eq_add_one]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (show j + 1 ≤ c from hi), eval_map]
    simp only [Complex.ofReal_mul]
    exact congrArg (fun x => parityCirclePoint θ ^ c * ((Real.sin θ : ℂ) * x))
      (eval₂_at_apply (p := K j) Complex.ofRealHom (Real.cos θ))

private theorem parityMode_shift (J K : ℕ → ℝ[X]) (c : ℕ) (i : ℕ ⊕ ℕ) (hi : parityOrder i < c) :
    parityMode J K c i = X * parityMode J K (c - 1) i := by
  unfold parityMode
  rw [show c - parityOrder i = 1 + (c - 1 - parityOrder i) by omega, pow_add, pow_one, mul_assoc]

private def parityInterval : Set ℝ := Ioo (-Real.pi) Real.pi

private theorem angular_integral_even {f : ℝ → ℂ} (hint : IntegrableOn f parityInterval)
    (hf : Function.Even f) :
    (∫ θ in parityInterval, f θ) = 2 * ∫ θ in Ioo 0 Real.pi, f θ := by
  have hπ := Real.pi_pos.le
  have hπn : -Real.pi ≤ 0 := neg_nonpos.mpr hπ
  have hππ : -Real.pi ≤ Real.pi := hπn.trans hπ
  have hL : IntervalIntegrable f volume (-Real.pi) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hπn).mpr
      (hint.mono_set (Ioo_subset_Ioo_right hπ))
  have hR : IntervalIntegrable f volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hπ).mpr
      (hint.mono_set (Ioo_subset_Ioo_left hπn))
  have href : (∫ θ in -Real.pi..0, f θ) = ∫ θ in 0..Real.pi, f θ := by
    have he (x : ℝ) : f (-x) = f x := hf x
    simpa only [he, neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (a := -Real.pi) (b := 0) f)
  rw [show (∫ θ in parityInterval, f θ) = ∫ θ in -Real.pi..Real.pi, f θ from by
      rw [intervalIntegral.integral_of_le hππ, integral_Ioc_eq_integral_Ioo]; rfl,
    ← intervalIntegral.integral_add_adjacent_intervals hL hR, href,
    intervalIntegral.integral_of_le hπ, integral_Ioc_eq_integral_Ioo, two_mul]

private theorem angular_integral_odd {f : ℝ → ℂ} (hf : Function.Odd f) :
    (∫ θ in parityInterval, f θ) = 0 := by
  have hππ : -Real.pi ≤ Real.pi := (neg_nonpos.mpr Real.pi_pos.le).trans Real.pi_pos.le
  have href := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) f
  have ho (x : ℝ) : f (-x) = -f x := hf x
  simp only [ho, neg_neg, intervalIntegral.integral_neg] at href
  have hz : (∫ θ in -Real.pi..Real.pi, f θ) = 0 := by
    exact neg_eq_self.mp href
  rwa [intervalIntegral.integral_of_le hππ, integral_Ioc_eq_integral_Ioo] at hz

private def parityAngularWeight (s θ : ℝ) : ℂ :=
  ((huaPickrellAngularPolynomialWeight s θ / (2 * Real.pi) : ℝ) : ℂ)

private def parityAngularPair (s : ℝ) (p q : ℂ[X]) : ℂ :=
  ∫ θ in parityInterval, p.eval (parityCirclePoint θ) * star (q.eval (parityCirclePoint θ)) *
    parityAngularWeight s θ

private theorem parityAngularWeight_integrable {s : ℝ} {P : ℕ → ℂ[X]}
    (hP : HuaPickrellAngularOrthonormalSequence s P) :
    IntegrableOn (parityAngularWeight s) parityInterval := by
  let κ := (P 0).coeff 0
  have hp0 : P 0 = C κ := eq_C_of_degree_eq_zero (by simpa using hP.1 0)
  have hκ : κ ≠ 0 := by
    intro hk
    have hz : P 0 = 0 := hp0.trans (by simp [hk])
    simpa [hz] using hP.1 0
  have hGram := hP.2 0 0
  change parityAngularPair s (P 0) (P 0) = (if (0 : ℕ) = 0 then 1 else 0) at hGram
  simp only [ite_true] at hGram
  unfold parityAngularPair at hGram
  rw [hp0] at hGram
  simp only [eval_C] at hGram
  have hi : IntegrableOn (fun θ => κ * star κ * parityAngularWeight s θ) parityInterval :=
    Integrable.of_integral_ne_zero (by rw [hGram]; exact one_ne_zero)
  have hne : κ * star κ ≠ 0 := mul_ne_zero hκ (star_ne_zero.mpr hκ)
  apply (hi.const_mul (κ * star κ)⁻¹).congr
  filter_upwards with θ
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private theorem parityCirclePoint_continuous : Continuous parityCirclePoint := by
  unfold parityCirclePoint
  fun_prop

private theorem parity_angular_pair_integrable {s : ℝ}
    (hW : IntegrableOn (parityAngularWeight s) parityInterval) (p q : ℂ[X]) :
    IntegrableOn (fun θ => p.eval (parityCirclePoint θ) * star (q.eval (parityCirclePoint θ)) *
      parityAngularWeight s θ) parityInterval := by
  have hg : Continuous (fun θ => p.eval (parityCirclePoint θ) * star (q.eval (parityCirclePoint θ))) :=
    (p.continuous.comp parityCirclePoint_continuous).mul
      ((q.continuous.comp parityCirclePoint_continuous).star)
  apply hW.bdd_mul hg.measurable.aestronglyMeasurable
  refine Eventually.of_forall fun θ => ?_
  rw [norm_mul, norm_star]
  exact mul_le_mul (norm_eval_exp_le_coefficientBound p θ) (norm_eval_exp_le_coefficientBound q θ)
    (norm_nonneg _) ((norm_nonneg _).trans (norm_eval_exp_le_coefficientBound p θ))

private theorem parityAngularPair_sum_left {s : ℝ}
    (hW : IntegrableOn (parityAngularWeight s) parityInterval) {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (F : ι → ℂ[X]) (g : ℂ[X]) :
    parityAngularPair s (∑ i, c i • F i) g = ∑ i, c i * parityAngularPair s (F i) g := by
  unfold parityAngularPair
  have hpoint (θ : ℝ) :
      (∑ i, c i • F i).eval (parityCirclePoint θ) * star (g.eval (parityCirclePoint θ)) * parityAngularWeight s θ =
        ∑ i, c i * ( (F i).eval (parityCirclePoint θ) * star (g.eval (parityCirclePoint θ)) *
          parityAngularWeight s θ) := by
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun i _ => (parity_angular_pair_integrable hW (F i) g).const_mul _)]
  simp_rw [integral_const_mul]

private theorem parityAngularPair_star_swap (s : ℝ) (p q : ℂ[X]) :
    star (parityAngularPair s p q) = parityAngularPair s q p := by
  unfold parityAngularPair
  simp_rw [← starRingEnd_apply, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with θ
  have hw : star (parityAngularWeight s θ) = parityAngularWeight s θ := Complex.conj_ofReal _
  simp only [starRingEnd_apply, star_mul, star_star, hw]
  ring

private def parityJacobiScale (s : ℝ) : ℝ := (2 : ℝ)^s / Real.pi

private theorem parityJacobiScale_pos (s : ℝ) : 0 < parityJacobiScale s := by
  unfold parityJacobiScale
  positivity

private theorem parityAngularWeight_eq (s θ : ℝ) :
    parityAngularWeight s θ = ((parityJacobiScale s / 2 * (1 + Real.cos θ)^s : ℝ) : ℂ) := by
  have hCh : ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = 2 * (1 + Real.cos θ) := qiuAngularChord_sq θ
  have hnonneg : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  unfold parityAngularWeight huaPickrellAngularPolynomialWeight parityJacobiScale
  norm_cast
  rw [show (2 : ℝ) * s = ((2 : ℕ) : ℝ) * s from rfl,
    Real.rpow_mul (norm_nonneg _), Real.rpow_natCast, hCh, Real.mul_rpow (by norm_num) hnonneg]
  ring

private theorem parityAngularWeight_even (s : ℝ) : Function.Even (parityAngularWeight s) := by
  intro θ
  rw [parityAngularWeight_eq s (-θ), parityAngularWeight_eq s θ, Real.cos_neg]

private theorem parityCirclePoint_pow_star (θ : ℝ) (c : ℕ) :
    parityCirclePoint θ ^ c * star (parityCirclePoint θ ^ c) = 1 := by
  rw [mul_comm, ← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    norm_pow, show ‖parityCirclePoint θ‖ = 1 from norm_exp_i θ, one_pow, one_pow, Complex.ofReal_one]

private theorem parityMode_angularPair_eq_integral (s : ℝ) (J K : ℕ → ℝ[X])
    (hJ : IsOrthonormalJacobiSequence (-1 / 2) (s - 1 / 2) J)
    (hK : IsOrthonormalJacobiSequence (1 / 2) (s + 1 / 2) K)
    (c : ℕ) (i j : ℕ ⊕ ℕ) (hi : parityOrder i ≤ c) (hj : parityOrder j ≤ c) (θ : ℝ) :
    (parityMode J K c i).eval (parityCirclePoint θ) *
      star ((parityMode J K c j).eval (parityCirclePoint θ)) * parityAngularWeight s θ =
        (parityFunction J K i θ : ℂ) * (parityFunction J K j θ : ℂ) * parityAngularWeight s θ := by
  rw [parityMode_eval J K hJ.1 hK.1 c i hi, parityMode_eval J K hJ.1 hK.1 c j hj]
  have hreal : star (parityFunction J K j θ : ℂ) = (parityFunction J K j θ : ℂ) :=
    Complex.conj_ofReal _
  rw [star_mul, hreal]
  calc
    _ = (parityCirclePoint θ ^ c * star (parityCirclePoint θ ^ c)) *
        ((parityFunction J K i θ : ℂ) * (parityFunction J K j θ : ℂ) * parityAngularWeight s θ) := by ring
    _ = _ := by rw [parityCirclePoint_pow_star, one_mul]

private def jacobiAngularTest (p q : ℝ[X]) (x : ℝ) : ℂ :=
  ((p.eval x * q.eval x : ℝ) : ℂ)

private theorem jacobiAngularTest_integral (α β : ℝ) (p q : ℝ[X]) :
    (∫ x in Ioo (-1 : ℝ) 1, ((1 - x)^α * (1 + x)^β : ℝ) • jacobiAngularTest p q x) =
      ((∫ x in Ioo (-1 : ℝ) 1, p.eval x * q.eval x * ((1 - x)^α * (1 + x)^β) : ℝ) : ℂ) := by
  simp only [jacobiAngularTest, Complex.real_smul, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

private theorem parity_integral_even_sector (s : ℝ) (p q : ℝ[X])
    (hi : IntegrableOn (fun θ => Complex.ofReal (p.eval (Real.cos θ)) * Complex.ofReal (q.eval (Real.cos θ)) *
      parityAngularWeight s θ) parityInterval) :
    (∫ θ in parityInterval, Complex.ofReal (p.eval (Real.cos θ)) * Complex.ofReal (q.eval (Real.cos θ)) *
      parityAngularWeight s θ) = (parityJacobiScale s : ℂ) *
        ((∫ x in Ioo (-1 : ℝ) 1, p.eval x * q.eval x *
          ((1 - x)^(-1 / 2 : ℝ) * (1 + x)^(s - 1 / 2)) : ℝ) : ℂ) := by
  let f (θ : ℝ) : ℂ := Complex.ofReal (p.eval (Real.cos θ)) * Complex.ofReal (q.eval (Real.cos θ)) * parityAngularWeight s θ
  have hf : Function.Even f := by
    intro θ
    dsimp only [f]
    rw [Real.cos_neg, parityAngularWeight_even s θ]
  have hJac := integral_jacobiWeight_eq_cosine (-1 / 2) (s - 1 / 2) (jacobiAngularTest p q)
  rw [show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, show s - 1 / 2 + 1 / 2 = s by ring] at hJac
  simp only [Real.rpow_zero, one_mul] at hJac
  have hpoint (θ : ℝ) : f θ = ((parityJacobiScale s / 2 : ℝ) : ℂ) *
      (((1 + Real.cos θ)^s : ℝ) • jacobiAngularTest p q (Real.cos θ)) := by
    simp only [f, parityAngularWeight_eq, jacobiAngularTest, Complex.real_smul, Complex.ofReal_mul]
    ring
  have hhalf : (∫ θ in Ioo 0 Real.pi, f θ) = ((parityJacobiScale s / 2 : ℝ) : ℂ) *
      ∫ θ in Ioo 0 Real.pi, ((1 + Real.cos θ)^s : ℝ) • jacobiAngularTest p q (Real.cos θ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hpoint)
  calc
    _ = 2 * ∫ θ in Ioo 0 Real.pi, f θ := angular_integral_even hi hf
    _ = _ := by
      rw [hhalf, ← hJac, jacobiAngularTest_integral, ← mul_assoc]
      congr 1
      push_cast
      ring

private theorem parity_integral_odd_sector (s : ℝ) (p q : ℝ[X])
    (hi : IntegrableOn (fun θ => Complex.ofReal (Real.sin θ * p.eval (Real.cos θ)) *
      Complex.ofReal (Real.sin θ * q.eval (Real.cos θ)) * parityAngularWeight s θ) parityInterval) :
    (∫ θ in parityInterval, Complex.ofReal (Real.sin θ * p.eval (Real.cos θ)) *
      Complex.ofReal (Real.sin θ * q.eval (Real.cos θ)) * parityAngularWeight s θ) = (parityJacobiScale s : ℂ) *
        ((∫ x in Ioo (-1 : ℝ) 1, p.eval x * q.eval x *
          ((1 - x)^(1 / 2 : ℝ) * (1 + x)^(s + 1 / 2)) : ℝ) : ℂ) := by
  let f (θ : ℝ) : ℂ := Complex.ofReal (Real.sin θ * p.eval (Real.cos θ)) *
    Complex.ofReal (Real.sin θ * q.eval (Real.cos θ)) * parityAngularWeight s θ
  have hf : Function.Even f := by
    intro θ
    dsimp only [f]
    rw [Real.cos_neg, Real.sin_neg, parityAngularWeight_even s θ]
    simp only [Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]
  have hJac := integral_jacobiWeight_eq_cosine (1 / 2) (s + 1 / 2) (jacobiAngularTest p q)
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, show s + 1 / 2 + 1 / 2 = s + 1 by ring] at hJac
  simp only [Real.rpow_one] at hJac
  have hhalf : (∫ θ in Ioo 0 Real.pi, f θ) = ((parityJacobiScale s / 2 : ℝ) : ℂ) *
      ∫ θ in Ioo 0 Real.pi,
        ((1 - Real.cos θ) * (1 + Real.cos θ)^(s+1) : ℝ) • jacobiAngularTest p q (Real.cos θ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hcos : -1 < Real.cos θ := by
      simpa only [Real.cos_pi] using Real.strictAntiOn_cos (Ioo_subset_Icc_self hθ)
        ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
    have hpos : 0 < 1 + Real.cos θ := by linarith
    have hsin : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hpow : (1 + Real.cos θ) ^ (s + 1) = (1 + Real.cos θ)^s * (1 + Real.cos θ) := by
      rw [Real.rpow_add hpos, Real.rpow_one]
    simp only [f, parityAngularWeight_eq, jacobiAngularTest, Complex.real_smul, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [hpow]
    calc
      _ = Real.sin θ ^ 2 * (p.eval (Real.cos θ) * q.eval (Real.cos θ) *
          (parityJacobiScale s / 2) * (1 + Real.cos θ)^s) := by ring
      _ = _ := by rw [hsin]; ring
  change (∫ θ in parityInterval, f θ) = _
  rw [angular_integral_even hi hf, hhalf, ← hJac, jacobiAngularTest_integral, ← mul_assoc]
  congr 1
  push_cast
  ring

private theorem parityMode_angularGram {s : ℝ} {J K : ℕ → ℝ[X]}
    (hW : IntegrableOn (parityAngularWeight s) parityInterval)
    (hJ : IsOrthonormalJacobiSequence (-1 / 2) (s - 1 / 2) J)
    (hK : IsOrthonormalJacobiSequence (1 / 2) (s + 1 / 2) K)
    (c : ℕ) (i j : ℕ ⊕ ℕ) (hi : parityOrder i ≤ c) (hj : parityOrder j ≤ c) :
    parityAngularPair s (parityMode J K c i) (parityMode J K c j) =
      if i = j then (parityJacobiScale s : ℂ) else 0 := by
  classical
  have hp := parityMode_angularPair_eq_integral s J K hJ hK c i j hi hj
  have hInt : IntegrableOn (fun θ => (parityFunction J K i θ : ℂ) *
      (parityFunction J K j θ : ℂ) * parityAngularWeight s θ) parityInterval :=
    (parity_angular_pair_integrable hW (parityMode J K c i) (parityMode J K c j)).congr
      (Eventually.of_forall hp)
  unfold parityAngularPair
  simp_rw [hp]
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      change (∫ θ in parityInterval, Complex.ofReal ((J a).eval (Real.cos θ)) *
        Complex.ofReal ((J b).eval (Real.cos θ)) * parityAngularWeight s θ) = _
      rw [parity_integral_even_sector s (J a) (J b) hInt, hJ.2 a b]
      by_cases hab : a = b <;> simp [hab]
    | inr b =>
      simp only [Sum.inl_ne_inr, ite_false]
      apply angular_integral_odd
      intro θ
      simp only [parityFunction, Sum.elim_inl, Sum.elim_inr, Real.cos_neg, Real.sin_neg,
        neg_mul, Complex.ofReal_neg, parityAngularWeight_even s θ]
      all_goals ring
  | inr a =>
    cases j with
    | inl b =>
      simp only [Sum.inr_ne_inl, ite_false]
      apply angular_integral_odd
      intro θ
      simp only [parityFunction, Sum.elim_inl, Sum.elim_inr, Real.cos_neg, Real.sin_neg,
        neg_mul, Complex.ofReal_neg, parityAngularWeight_even s θ]
    | inr b =>
      change (∫ θ in parityInterval, Complex.ofReal (Real.sin θ * (K a).eval (Real.cos θ)) *
        Complex.ofReal (Real.sin θ * (K b).eval (Real.cos θ)) * parityAngularWeight s θ) = _
      rw [parity_integral_odd_sector s (K a) (K b) hInt, hK.2 a b]
      by_cases hab : a = b <;> simp [hab]

private theorem exists_degree_expansion (P : ℕ → ℂ[X])
    (hP : ∀ j, (P j).degree = (j : WithBot ℕ)) (d : ℕ) (Q : ℂ[X])
    (hQ : Q.degree < (d : WithBot ℕ)) :
    ∃ a : Fin d → ℂ, ∑ i : Fin d, a i • P i = Q := by
  let S : Polynomial.Sequence ℂ := ⟨P, hP⟩
  have hSpan := S.span_degreeLT (m := d) (fun j _ =>
    isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero j)))
  have hRange : Set.range (fun i : Fin d => P i) = S '' Iio d := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
  rw [hRange, hSpan, mem_degreeLT]
  exact hQ

private theorem parityAngularPair_low {s : ℝ} {P : ℕ → ℂ[X]}
    (hP : HuaPickrellAngularOrthonormalSequence s P) (d : ℕ) (Q : ℂ[X])
    (hQ : Q.degree < (d : WithBot ℕ)) : parityAngularPair s (P d) Q = 0 := by
  obtain ⟨a, ha⟩ := exists_degree_expansion P hP.1 d Q hQ
  have hz : parityAngularPair s Q (P d) = 0 := by
    rw [← ha, parityAngularPair_sum_left (parityAngularWeight_integrable hP)]
    apply Finset.sum_eq_zero
    intro i _
    have h := hP.2 i d
    change parityAngularPair s (P i) (P d) = (if (i : ℕ) = d then 1 else 0) at h
    rw [h, ite_eq_right (ne_of_lt i.isLt), mul_zero]
  rw [← parityAngularPair_star_swap, hz, star_zero]

private theorem parityAngularPair_shift (s : ℝ) (p q : ℂ[X]) :
    parityAngularPair s (X * p) (X * q) = parityAngularPair s p q := by
  unfold parityAngularPair
  apply integral_congr_ae
  filter_upwards with θ
  simp only [eval_mul, eval_X, star_mul]
  have hz : parityCirclePoint θ * star (parityCirclePoint θ) = 1 := by
    simpa only [pow_one] using parityCirclePoint_pow_star θ 1
  calc
    _ = (parityCirclePoint θ * star (parityCirclePoint θ)) *
      (p.eval (parityCirclePoint θ) * star (q.eval (parityCirclePoint θ)) * parityAngularWeight s θ) := by ring
    _ = _ := by rw [hz, one_mul]

private abbrev ParityIndex (n : ℕ) := Fin (n + 1) ⊕ Fin n

private def parityIndexValue {n : ℕ} (i : ParityIndex n) : ℕ ⊕ ℕ :=
  i.map Fin.val Fin.val

private theorem parityIndexValue_injective (n : ℕ) :
    Function.Injective (parityIndexValue : ParityIndex n → ℕ ⊕ ℕ) := by
  intro i j hij
  cases i <;> cases j <;> simp_all [parityIndexValue, Fin.ext_iff]

private theorem parityOrder_index_le {n : ℕ} (i : ParityIndex n) : parityOrder (parityIndexValue i) ≤ n := by
  cases i with
  | inl a => exact Nat.le_of_lt_succ a.isLt
  | inr a => exact a.isLt

private def parityIndexedMode (J K : ℕ → ℝ[X]) (n : ℕ) (i : ParityIndex n) : ℂ[X] :=
  parityMode J K n (parityIndexValue i)

private theorem parityIndexedGram {s : ℝ} {J K : ℕ → ℝ[X]}
    (hW : IntegrableOn (parityAngularWeight s) parityInterval)
    (hJ : IsOrthonormalJacobiSequence (-1 / 2) (s - 1 / 2) J)
    (hK : IsOrthonormalJacobiSequence (1 / 2) (s + 1 / 2) K)
    (n : ℕ) (i j : ParityIndex n) :
    parityAngularPair s (parityIndexedMode J K n i) (parityIndexedMode J K n j) =
      if i = j then (parityJacobiScale s : ℂ) else 0 := by
  unfold parityIndexedMode
  rw [parityMode_angularGram hW hJ hK n _ _ (parityOrder_index_le i) (parityOrder_index_le j)]
  simp only [(parityIndexValue_injective n).eq_iff]

private theorem parityIndexedMode_natDegree_le (J K : ℕ → ℝ[X]) (n : ℕ) (i : ParityIndex n) :
    (parityIndexedMode J K n i).natDegree ≤ 2 * n :=
  (parityMode_natDegree_le J K n _ (parityOrder_index_le i)).trans (by
    have := parityOrder_index_le i
    omega)

private theorem parityIndexedMode_retrieve_coefficient {s : ℝ} {J K : ℕ → ℝ[X]}
    (hW : IntegrableOn (parityAngularWeight s) parityInterval)
    (hJ : IsOrthonormalJacobiSequence (-1 / 2) (s - 1 / 2) J)
    (hK : IsOrthonormalJacobiSequence (1 / 2) (s + 1 / 2) K)
    (n : ℕ) (a : ParityIndex n → ℂ) (i : ParityIndex n) :
    parityAngularPair s (∑ j, a j • parityIndexedMode J K n j) (parityIndexedMode J K n i) =
      a i * (parityJacobiScale s : ℂ) := by
  classical
  rw [parityAngularPair_sum_left hW]
  simp_rw [parityIndexedGram hW hJ hK]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private theorem exists_parityIndexedMode_expansion {s : ℝ} {J K : ℕ → ℝ[X]}
    (hW : IntegrableOn (parityAngularWeight s) parityInterval)
    (hJ : IsOrthonormalJacobiSequence (-1 / 2) (s - 1 / 2) J)
    (hK : IsOrthonormalJacobiSequence (1 / 2) (s + 1 / 2) K)
    (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ 2*n) :
    ∃ a : ParityIndex n → ℂ, ∑ i, a i • parityIndexedMode J K n i = p := by
  classical
  let V := degreeLT ℂ (2*n + 1)
  let e := degreeLTEquiv ℂ (2*n + 1)
  let : FiniteDimensional ℂ V := FiniteDimensional.of_injective e.toLinearMap e.injective
  have hMem (q : ℂ[X]) (h : q.natDegree ≤ 2*n) : q ∈ V :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast (show q.natDegree < 2*n + 1 by omega)))
  let F (i : ParityIndex n) : V :=
    ⟨parityIndexedMode J K n i, hMem _ (parityIndexedMode_natDegree_le J K n i)⟩
  have hLI : LinearIndependent ℂ F := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have ha' : (∑ j, a j • parityIndexedMode J K n j) = 0 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using
        congrArg (fun q : V => q.val) ha
    have hc := parityIndexedMode_retrieve_coefficient hW hJ hK n a i
    rw [ha'] at hc
    have hz : parityAngularPair s 0 (parityIndexedMode J K n i) = 0 := by simp [parityAngularPair]
    rw [hz] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_right (by exact_mod_cast (parityJacobiScale_pos s).ne')
  have hFinrank : Module.finrank ℂ V = 2*n + 1 := by
    rw [e.finrank_eq]
    simp
  have hCard : Fintype.card (ParityIndex n) = Module.finrank ℂ V := by
    rw [hFinrank]
    simp only [ParityIndex, Fintype.card_sum, Fintype.card_fin]
    omega
  have hSpan := hLI.span_eq_top_of_card_eq_finrank' hCard
  have hv : (⟨p, hMem p hp⟩ : V) ∈ Submodule.span ℂ (Set.range F) := by rw [hSpan]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  refine ⟨a, ?_⟩
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg (fun q : V => q.val) ha

private theorem parityIndexedMode_coeff_bound {s : ℝ} {J K : ℕ → ℝ[X]}
    (hW : IntegrableOn (parityAngularWeight s) parityInterval)
    (hJ : IsOrthonormalJacobiSequence (-1 / 2) (s - 1 / 2) J)
    (hK : IsOrthonormalJacobiSequence (1 / 2) (s + 1 / 2) K)
    (n : ℕ) (p : ℂ[X]) (a : ParityIndex n → ℂ)
    (ha : ∑ i, a i • parityIndexedMode J K n i = p) (hNorm : parityAngularPair s p p = 1)
    (i : ParityIndex n) : ‖a i‖ ≤ Real.sqrt (parityJacobiScale s)⁻¹ := by
  have hscale := parityJacobiScale_pos s
  have hcoef (j : ParityIndex n) : parityAngularPair s (parityIndexedMode J K n j) p =
      star (a j * (parityJacobiScale s : ℂ)) := by
    rw [← parityAngularPair_star_swap, ← ha]
    rw [parityIndexedMode_retrieve_coefficient hW hJ hK]
  have hSum := parityAngularPair_sum_left hW a (parityIndexedMode J K n) p
  rw [ha, hNorm] at hSum
  simp_rw [hcoef] at hSum
  have hTerm (j : ParityIndex n) : (a j * star (a j * (parityJacobiScale s : ℂ))).re =
      ‖a j‖^2 * parityJacobiScale s := by
    have hReal : star (parityJacobiScale s : ℂ) = (parityJacobiScale s : ℂ) := Complex.conj_ofReal _
    rw [star_mul, hReal]
    calc
      _ = (star (a j) * a j * (parityJacobiScale s : ℂ)).re := by congr 1; ring
      _ = _ := by
        rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
          ← Complex.ofReal_mul, Complex.ofReal_re]
  have hReal := congrArg Complex.re hSum
  simp only [Complex.one_re, Complex.re_sum, hTerm, ← Finset.sum_mul] at hReal
  have hVal : (∑ j : ParityIndex n, ‖a j‖^2) = (parityJacobiScale s)⁻¹ := by
    calc
      _ = ((∑ j : ParityIndex n, ‖a j‖^2) * parityJacobiScale s) * (parityJacobiScale s)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hscale.ne', mul_one]
      _ = _ := by rw [← hReal, one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (inv_nonneg.mpr hscale.le), ← hVal]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (‖a j‖)) (Finset.mem_univ i)

private theorem parityTopMode_bound {s : ℝ} {J K : ℕ → ℝ[X]}
    (hW : IntegrableOn (parityAngularWeight s) parityInterval)
    (hJ : IsOrthonormalJacobiSequence (-1 / 2) (s - 1 / 2) J)
    (hK : IsOrthonormalJacobiSequence (1 / 2) (s + 1 / 2) K)
    (n : ℕ) (hn : 0 < n) (p : ℂ[X]) (hp : p.natDegree ≤ 2*n)
    (hNorm : parityAngularPair s p p = 1)
    (hLow : ∀ i, parityOrder i < n → parityAngularPair s p (parityMode J K n i) = 0)
    (θ : ℝ) :
    ‖p.eval (parityCirclePoint θ)‖ ≤ Real.sqrt (parityJacobiScale s)⁻¹ *
      (|(J n).eval (Real.cos θ)| + |Real.sin θ| * |(K (n - 1)).eval (Real.cos θ)|) := by
  classical
  obtain ⟨a, ha⟩ := exists_parityIndexedMode_expansion hW hJ hK n p hp
  have hZero (i : ParityIndex n) (hi : parityOrder (parityIndexValue i) < n) : a i = 0 := by
    have hCoef := parityIndexedMode_retrieve_coefficient hW hJ hK n a i
    rw [ha] at hCoef
    have hz : parityAngularPair s p (parityIndexedMode J K n i) = 0 := hLow _ hi
    rw [hz] at hCoef
    exact (mul_eq_zero.mp hCoef.symm).resolve_right (by exact_mod_cast (parityJacobiScale_pos s).ne')
  let iJ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let iK : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hTwo : p = a (Sum.inl iJ) • parityMode J K n (Sum.inl n) +
      a (Sum.inr iK) • parityMode J K n (Sum.inr (n-1)) := by
    rw [← ha, Fintype.sum_sum_type]
    congr 1
    · rw [Finset.sum_eq_single iJ]
      · rfl
      · intro i _ hi
        have hi' : (i : ℕ) ≠ n := fun h => hi (Fin.ext h)
        have hlt : parityOrder (parityIndexValue (Sum.inl i : ParityIndex n)) < n := by
          change (i : ℕ) < n
          have := i.isLt
          omega
        rw [hZero (Sum.inl i) hlt, zero_smul]
      · simp
    · rw [Finset.sum_eq_single iK]
      · rfl
      · intro i _ hi
        have hi' : (i : ℕ) ≠ n-1 := fun h => hi (Fin.ext h)
        have hlt : parityOrder (parityIndexValue (Sum.inr i : ParityIndex n)) < n := by
          change (i : ℕ) + 1 < n
          have := i.isLt
          omega
        rw [hZero (Sum.inr i) hlt, zero_smul]
      · simp
  have hEval : p.eval (parityCirclePoint θ) = parityCirclePoint θ ^ n *
      (a (Sum.inl iJ) * Complex.ofReal ((J n).eval (Real.cos θ)) +
        a (Sum.inr iK) * Complex.ofReal (Real.sin θ * (K (n-1)).eval (Real.cos θ))) := by
    rw [hTwo, eval_add, eval_smul, eval_smul,
      parityMode_eval J K hJ.1 hK.1 n (Sum.inl n) le_rfl,
      parityMode_eval J K hJ.1 hK.1 n (Sum.inr (n-1)) (by change n-1+1 ≤ n; omega)]
    simp only [parityFunction, Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
    ring
  rw [hEval, norm_mul, norm_pow, show ‖parityCirclePoint θ‖ = 1 from norm_exp_i θ, one_pow, one_mul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (parityIndexedMode_coeff_bound hW hJ hK n p a ha hNorm _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (parityIndexedMode_coeff_bound hW hJ hK n p a ha hNorm _)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)))

/-- Golinskii (6a,b) for the single Hua–Pickrell singularity. The cosine and sine lifts
are the two parity sectors of the centered angular polynomial. Their common normalization
bounds the two top Jacobi coefficients uniformly in the degree. -/
theorem golinskiiJacobiParityBound_of_orthonormality {s : ℝ} {P : ℕ → ℂ[X]} {J K : ℕ → ℝ[X]}
    (hP : HuaPickrellAngularOrthonormalSequence s P)
    (hJ : IsOrthonormalJacobiSequence (-1 / 2) (s - 1 / 2) J)
    (hK : IsOrthonormalJacobiSequence (1 / 2) (s + 1 / 2) K) :
    GolinskiiJacobiParityBound P J K := by
  let A := Real.sqrt (parityJacobiScale s)⁻¹
  have hW := parityAngularWeight_integrable hP
  have hDeg (j : ℕ) : (P j).natDegree ≤ j := natDegree_le_iff_degree_le.mpr (hP.1 j).le
  have hNorm (j : ℕ) : parityAngularPair s (P j) (P j) = 1 := by
    have h := hP.2 j j
    change parityAngularPair s (P j) (P j) = (if j = j then 1 else 0) at h
    simpa only [ite_true] using h
  refine ⟨A, Real.sqrt_nonneg _, ?_⟩
  intro n hn θ _
  have hn₀ : 0 < n := by omega
  constructor
  · apply parityTopMode_bound hW hJ hK n hn₀ (P (2*n)) (hDeg _) (hNorm _) _ θ
    intro i hi
    apply parityAngularPair_low hP
    have hd := parityMode_natDegree_le J K n i hi.le
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show
      (parityMode J K n i).natDegree < 2*n by omega))
  · let p : ℂ[X] := X * P (2*n-1)
    have hp : p.natDegree ≤ 2*n := by
      have h := natDegree_mul_le (p := (X : ℂ[X])) (q := P (2*n-1))
      rw [natDegree_X] at h
      have := hDeg (2*n-1)
      change (X * P (2*n-1)).natDegree ≤ _
      omega
    have hpNorm : parityAngularPair s p p = 1 := (parityAngularPair_shift s _ _).trans (hNorm _)
    have hpLow (i : ℕ ⊕ ℕ) (hi : parityOrder i < n) :
        parityAngularPair s p (parityMode J K n i) = 0 := by
      rw [parityMode_shift J K n i hi]
      change parityAngularPair s (X * P (2*n-1)) (X * parityMode J K (n-1) i) = 0
      rw [parityAngularPair_shift]
      apply parityAngularPair_low hP
      have hd := parityMode_natDegree_le J K (n-1) i (by omega)
      exact degree_le_natDegree.trans_lt (by exact_mod_cast (show
        (parityMode J K (n-1) i).natDegree < 2*n-1 by omega))
    have h := parityTopMode_bound hW hJ hK n hn₀ p hp hpNorm hpLow θ
    have he : ‖p.eval (parityCirclePoint θ)‖ = ‖(P (2*n-1)).eval (parityCirclePoint θ)‖ := by
      simp only [p, eval_mul, eval_X, norm_mul, show ‖parityCirclePoint θ‖ = 1 from norm_exp_i θ, one_mul]
    rwa [he] at h

end ISDE
