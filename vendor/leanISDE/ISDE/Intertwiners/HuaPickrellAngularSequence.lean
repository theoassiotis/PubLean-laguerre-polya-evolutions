import ISDE.Intertwiners.HuaPickrellCayleySmallSquare
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The degree-indexed orthonormal polynomials for the real angular
Hua–Pickrell weight in Qiu, arXiv:1410.1167v1, (22)–(24).
We orthogonalize the monomials in the rank-independent angular pairing.
The depth-zero Cayley transport verifies integrability and positivity of
that pairing for the full parameter range. -/

open Filter Finset MeasureTheory Polynomial Set

namespace ISDE

noncomputable section

open CauchyMoments

private abbrev angularFeature (s : ℝ) (P : ℂ[X]) (x : ℝ) : ℂ :=
  angularCayleyFeature s 0 P x

private def angularPair (s : ℝ) (P Q : ℂ[X]) : ℂ :=
  ∫ x, angularFeature s P x * star (angularFeature s Q x)

private theorem angularFeature_eq (s : ℝ) (P : ℂ[X]) (x : ℝ) :
    angularFeature s P x = (angularCayleyFeatureScale s 0 x : ℂ) * P.eval (scalarCayley x) := by
  simp [angularFeature, angularCayleyFeature]

private theorem continuous_scalarCayley_for_angularPair : Continuous scalarCayley := by
  unfold scalarCayley
  exact (continuous_const.sub Complex.continuous_ofReal).div
    (continuous_const.add Complex.continuous_ofReal) scalarCayley_denominator_ne_zero

private theorem continuous_angularFeature (s : ℝ) (P : ℂ[X]) : Continuous (angularFeature s P) := by
  have hweight : Continuous (cauchyWeight (s + 1)) := by
    unfold cauchyWeight
    exact (show Continuous (fun x : ℝ => 1 + x ^ 2) from by fun_prop).rpow_const
      (fun x => Or.inl (by positivity))
  have hscale : Continuous (angularCayleyFeatureScale s 0) := by
    unfold angularCayleyFeatureScale
    rw [show (((0 : ℕ) + 1 : ℕ) : ℝ) = 1 by norm_num]
    exact (Real.continuous_sqrt.comp hweight).const_mul _
  rw [funext (angularFeature_eq s P)]
  exact (Complex.continuous_ofReal.comp hscale).mul
    (P.continuous.comp continuous_scalarCayley_for_angularPair)

private theorem angularFeature_nonzero_somewhere (s : ℝ) (P : ℂ[X]) (hP : P ≠ 0) :
    ∃ x : ℝ, angularFeature s P x ≠ 0 := by
  have hFinite : Set.Finite {z : ℂ | P.IsRoot z} := Polynomial.finite_setOfPred_isRoot hP
  have hInfinite : Set.Infinite (Set.range scalarCayley) := Set.infinite_range_of_injective
    scalarCayley_injective
  have hEval : ∃ x : ℝ, P.eval (scalarCayley x) ≠ 0 := by
    by_contra! h
    exact hInfinite (hFinite.subset (by rintro _ ⟨x, rfl⟩; exact h x))
  obtain ⟨x, hx⟩ := hEval
  have hscale : 0 < angularCayleyFeatureScale s 0 x := by
    unfold angularCayleyFeatureScale
    apply mul_pos (by positivity)
    exact Real.sqrt_pos.2 (cauchyWeight_pos _ _)
  exact ⟨x, (angularFeature_eq s P x) ▸
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hscale.ne') hx⟩

private theorem exists_bound_cayley_eval (P : ℂ[X]) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖P.eval (scalarCayley x)‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => (hB _ ?_).trans (le_max_left _ _)⟩
  rw [Metric.mem_sphere, dist_zero_right, scalarCayley_norm]

private theorem integrable_angularFeature_pair (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (P Q : ℂ[X]) : Integrable (fun x => angularFeature s P x * star (angularFeature s Q x)) := by
  obtain ⟨BP, hBP, hP⟩ := exists_bound_cayley_eval P
  obtain ⟨BQ, hBQ, hQ⟩ := exists_bound_cayley_eval Q
  let f (x : ℝ) : ℂ := P.eval (scalarCayley x) * star (Q.eval (scalarCayley x))
  have hf : Continuous f := (P.continuous.comp continuous_scalarCayley_for_angularPair).mul
    ((Q.continuous.comp continuous_scalarCayley_for_angularPair).star)
  let w (x : ℝ) : ℝ := ((2 : ℝ) ^ (2 * s) / Real.pi) * cauchyWeight (s + 1) x
  have hw : Integrable w := (integrable_cauchyWeight (s + 1) (by linarith)).const_mul _
  have hpoint (x : ℝ) : angularFeature s P x * star (angularFeature s Q x) = f x * (w x : ℂ) := by
    rw [angularFeature, angularCayleyFeature_mul_star]
    simp only [f, w, cauchyWeight, show -s - 1 = -(s + 1) by ring]
  simp_rw [hpoint]
  apply hw.ofReal.bdd_mul hf.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  simp only [f, norm_mul, norm_star]
  exact mul_le_mul (hP x) (hQ x) (norm_nonneg _) hBP

private theorem angularPair_star_swap (s : ℝ) (P Q : ℂ[X]) :
    star (angularPair s P Q) = angularPair s Q P := by
  unfold angularPair
  simp_rw [← starRingEnd_apply, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [starRingEnd_apply, star_mul, star_star]

private theorem angularPair_self_eq_ofReal (s : ℝ) (P : ℂ[X]) :
    angularPair s P P = ((∫ x, ‖angularFeature s P x‖ ^ 2 : ℝ) : ℂ) := by
  unfold angularPair
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm, ← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]

private theorem angularPair_re_pos (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (P : ℂ[X]) (hP : P ≠ 0) :
    0 < (angularPair s P P).re := by
  rw [angularPair_self_eq_ofReal, Complex.ofReal_re]
  let f (x : ℝ) := ‖angularFeature s P x‖ ^ 2
  have hf : Continuous f := (continuous_angularFeature s P).norm.pow 2
  have hi : Integrable f := (integrable_angularFeature_pair s hs P P).re.congr
    (Eventually.of_forall fun x => by
      change (angularFeature s P x * star (angularFeature s P x)).re = f x
      rw [mul_comm, ← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq])
  apply (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hi).mpr
  have hOpen : IsOpen (Function.support f) := (isClosed_eq hf continuous_const).isOpen_compl
  obtain ⟨x, hx⟩ := angularFeature_nonzero_somewhere s P hP
  exact hOpen.measure_pos volume ⟨x, pow_ne_zero _ (norm_ne_zero_iff.mpr hx)⟩

private theorem angularPair_sub_left (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (P Q G : ℂ[X]) :
    angularPair s (P - Q) G = angularPair s P G - angularPair s Q G := by
  unfold angularPair
  have hpoint (x : ℝ) : angularFeature s (P - Q) x * star (angularFeature s G x) =
      angularFeature s P x * star (angularFeature s G x) -
        angularFeature s Q x * star (angularFeature s G x) := by
    simp only [angularFeature_eq, eval_sub, mul_sub, sub_mul]
  simp_rw [hpoint]
  exact integral_sub (integrable_angularFeature_pair s hs P G) (integrable_angularFeature_pair s hs Q G)

private theorem angularPair_C_mul_left (s : ℝ) (a : ℂ) (P Q : ℂ[X]) :
    angularPair s (C a * P) Q = a * angularPair s P Q := by
  unfold angularPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [angularFeature_eq, eval_mul, eval_C]
  ring

private theorem angularPair_C_mul_right (s : ℝ) (a : ℂ) (P Q : ℂ[X]) :
    angularPair s P (C a * Q) = star a * angularPair s P Q := by
  rw [← angularPair_star_swap s (C a * Q) P, angularPair_C_mul_left, star_mul,
    angularPair_star_swap]
  exact mul_comm _ _

private theorem angularPair_sum_left (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    {ι : Type*} [Fintype ι] (a : ι → ℂ) (P : ι → ℂ[X]) (Q : ℂ[X]) :
    angularPair s (∑ i, C (a i) * P i) Q = ∑ i, a i * angularPair s (P i) Q := by
  unfold angularPair
  have hpoint (x : ℝ) :
      angularFeature s (∑ i, C (a i) * P i) x * star (angularFeature s Q x) =
        ∑ i, a i * (angularFeature s (P i) x * star (angularFeature s Q x)) := by
    simp only [angularFeature_eq, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun i _ => (integrable_angularFeature_pair s hs (P i) Q).const_mul _)]
  simp_rw [integral_const_mul]

private def angularProjectionResidual (s : ℝ) (n : ℕ) (P : Fin n → ℂ[X]) : ℂ[X] :=
  X ^ n - ∑ i : Fin n, C (angularPair s (X ^ n) (P i)) * P i

private def angularGramSchmidtStep (s : ℝ) (n : ℕ) (P : Fin n → ℂ[X]) : ℂ[X] :=
  let R := angularProjectionResidual s n P
  C (((Real.sqrt (angularPair s R R).re)⁻¹ : ℝ) : ℂ) * R

private theorem degree_angularProjection_lt (s : ℝ) (n : ℕ) (P : Fin n → ℂ[X])
    (hP : ∀ i, (P i).degree = (i.val : WithBot ℕ)) :
    (∑ i : Fin n, C (angularPair s (X ^ n) (P i)) * P i).degree < ((X : ℂ[X]) ^ n).degree := by
  rw [degree_X_pow]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by simp)).mpr ?_)
  intro i _
  rw [← smul_eq_C_mul]
  exact (degree_smul_le _ _).trans_lt (hP i ▸ WithBot.coe_lt_coe.mpr i.isLt)

private theorem degree_angularProjectionResidual (s : ℝ) (n : ℕ) (P : Fin n → ℂ[X])
    (hP : ∀ i, (P i).degree = (i.val : WithBot ℕ)) :
    (angularProjectionResidual s n P).degree = (n : WithBot ℕ) :=
  (degree_sub_eq_left_of_degree_lt (degree_angularProjection_lt s n P hP)).trans (degree_X_pow n)

private theorem monic_angularProjectionResidual (s : ℝ) (n : ℕ) (P : Fin n → ℂ[X])
    (hP : ∀ i, (P i).degree = (i.val : WithBot ℕ)) : (angularProjectionResidual s n P).Monic :=
  (leadingCoeff_sub_of_degree_lt (degree_angularProjection_lt s n P hP)).trans (leadingCoeff_X_pow _)

private theorem angularGramSchmidtStep_spec (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (n : ℕ) (P : Fin n → ℂ[X]) (hP : ∀ i, (P i).degree = (i.val : WithBot ℕ))
    (hGram : ∀ i j, angularPair s (P i) (P j) = if i = j then 1 else 0) :
    let Q := angularGramSchmidtStep s n P
    Q.degree = (n : WithBot ℕ) ∧ angularPair s Q Q = 1 ∧
      ∀ i, angularPair s Q (P i) = 0 := by
  let R := angularProjectionResidual s n P
  have hDeg : R.degree = (n : WithBot ℕ) := degree_angularProjectionResidual s n P hP
  have hR : R ≠ 0 := fun h => by simp [h] at hDeg
  have hPos := angularPair_re_pos s hs R hR
  have hSelf : angularPair s R R = ((angularPair s R R).re : ℂ) := by
    rw [angularPair_self_eq_ofReal, Complex.ofReal_re]
  let a : ℝ := (Real.sqrt (angularPair s R R).re)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.2 hPos)
  have hnorm : a * a * (angularPair s R R).re = 1 := by
    dsimp only [a]
    rw [← pow_two, inv_pow, Real.sq_sqrt hPos.le, inv_mul_cancel₀ hPos.ne']
  have hOrth (i : Fin n) : angularPair s R (P i) = 0 := by
    unfold R angularProjectionResidual
    rw [angularPair_sub_left s hs, angularPair_sum_left s hs]
    simp [hGram]
  change (C (a : ℂ) * R).degree = _ ∧ angularPair s (C (a : ℂ) * R) (C (a : ℂ) * R) = 1 ∧ _
  refine ⟨?_, ?_, fun i => ?_⟩
  · exact (degree_C_mul (Complex.ofReal_ne_zero.mpr ha.ne')).trans hDeg
  · rw [angularPair_C_mul_left, angularPair_C_mul_right, Complex.star_def, Complex.conj_ofReal,
      ← mul_assoc, hSelf, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hnorm, Complex.ofReal_one]
  · change angularPair s (C (a : ℂ) * R) (P i) = 0
    simp only [angularPair_C_mul_left, hOrth, mul_zero]

/-- The circle polynomials from the same Gram–Schmidt construction at
every degree. Their positive real scaling fixes the normalization. -/
def huaPickrellAngularPolynomial (s : ℝ) (n : ℕ) : ℂ[X] :=
  Nat.strongRecOn n (fun m rec => angularGramSchmidtStep s m (fun i => rec i.val i.isLt))

private theorem huaPickrellAngularPolynomial_eq_step (s : ℝ) (n : ℕ) :
    huaPickrellAngularPolynomial s n =
      angularGramSchmidtStep s n (fun i => huaPickrellAngularPolynomial s i.val) :=
  Nat.strongRecOn_eq (fun m rec => angularGramSchmidtStep s m (fun i => rec i.val i.isLt)) n

private theorem huaPickrellAngularPolynomial_spec (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (n : ℕ) :
    (huaPickrellAngularPolynomial s n).degree = (n : WithBot ℕ) ∧
      angularPair s (huaPickrellAngularPolynomial s n) (huaPickrellAngularPolynomial s n) = 1 ∧
      ∀ j < n, angularPair s (huaPickrellAngularPolynomial s n) (huaPickrellAngularPolynomial s j) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let P (i : Fin n) := huaPickrellAngularPolynomial s i.val
    have hDeg (i : Fin n) : (P i).degree = (i.val : WithBot ℕ) := (ih i.val i.isLt).1
    have hGram (i j : Fin n) : angularPair s (P i) (P j) = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst j
        simpa only [ite_true] using (ih i.val i.isLt).2.1
      rw [ite_eq_right hij]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · change angularPair s (huaPickrellAngularPolynomial s i.val) (huaPickrellAngularPolynomial s j.val) = 0
        rw [← angularPair_star_swap, (ih j.val j.isLt).2.2 i.val hlt, star_zero]
      · exact (ih i.val i.isLt).2.2 j.val hgt
    have h := angularGramSchmidtStep_spec s hs n P hDeg hGram
    rw [huaPickrellAngularPolynomial_eq_step s n]
    change (angularGramSchmidtStep s n P).degree = _ ∧
      angularPair s (angularGramSchmidtStep s n P) (angularGramSchmidtStep s n P) = 1 ∧ _
    exact ⟨h.1, h.2.1, fun j hj => h.2.2 ⟨j, hj⟩⟩

/-- The actual angular orthonormal sequence for every real parameter in
the Hua–Pickrell range. -/
theorem huaPickrellAngularPolynomial_isOrthonormal (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    HuaPickrellAngularOrthonormalSequence s (huaPickrellAngularPolynomial s) := by
  refine ⟨fun n => (huaPickrellAngularPolynomial_spec s hs n).1, fun i j => ?_⟩
  rw [cayleyAngularPair_integral s 0]
  change angularPair s (huaPickrellAngularPolynomial s i) (huaPickrellAngularPolynomial s j) =
    if i = j then 1 else 0
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, ← angularPair_star_swap,
      (huaPickrellAngularPolynomial_spec s hs j).2.2 i hlt, star_zero]
  · simpa only [ite_true] using (huaPickrellAngularPolynomial_spec s hs i).2.1
  · rw [ite_eq_right hgt.ne', (huaPickrellAngularPolynomial_spec s hs i).2.2 j hgt]

theorem exists_huaPickrellAngularOrthonormalSequence (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    ∃ P, HuaPickrellAngularOrthonormalSequence s P :=
  ⟨huaPickrellAngularPolynomial s, huaPickrellAngularPolynomial_isOrthonormal s hs⟩

/-- The leading coefficients have the usual positive real normalization. -/
theorem huaPickrellAngularPolynomial_leadingCoeff_pos (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (n : ℕ) :
    ∃ a : ℝ, 0 < a ∧ (huaPickrellAngularPolynomial s n).leadingCoeff = (a : ℂ) := by
  let P (i : Fin n) := huaPickrellAngularPolynomial s i.val
  let R := angularProjectionResidual s n P
  have hR : R.Monic := monic_angularProjectionResidual s n P
    (fun i => (huaPickrellAngularPolynomial_spec s hs i.val).1)
  let a : ℝ := (Real.sqrt (angularPair s R R).re)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.2 (angularPair_re_pos s hs R hR.ne_zero))
  refine ⟨a, ha, ?_⟩
  rw [huaPickrellAngularPolynomial_eq_step]
  exact hR.leadingCoeff_C_mul _

end

end ISDE
