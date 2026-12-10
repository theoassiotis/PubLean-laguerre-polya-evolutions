module

public import OrbitalBeta.Foundations.DiagonalCharacteristic
public import OrbitalBeta.Foundations.WeightedTraceExponential

/-! Uniform exponential moments for the actual paired Gaussian/Gamma partial sums. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology BigOperators ENNReal
namespace OrbitalBeta.Foundations
open Draft

private theorem integrable_exp_centered_gamma {θ a s : ℝ} (hθ : 0 < θ) (hs : s*a < θ) :
    Integrable (fun y : ℝ => exp (s*(a*(y-1)))) (gammaMeasure θ θ) := by
  have h := (integrable_exp_mul_gammaMeasure hθ hθ hs).const_mul (exp (-(s*a)))
  convert h using 1
  funext y
  rw [← exp_add]
  congr 1
  ring

private theorem integral_exp_centered_gamma {θ a s : ℝ} (hθ : 0 < θ) (hs : s*a < θ) :
    (∫ y : ℝ, exp (s*(a*(y-1))) ∂gammaMeasure θ θ) =
      exp (-(s*a)) * (1-s*a/θ)^(-θ) := by
  have he : (fun y : ℝ => exp (s*(a*(y-1)))) =
      (fun y : ℝ => exp (-(s*a))*exp ((s*a)*y)) := by
    funext y
    rw [← exp_add]
    congr 1
    ring
  rw [he, integral_const_mul]
  exact congrArg (exp (-(s*a)) * ·) (mgf_id_gammaMeasure' hθ hθ hs)

private theorem integral_exp_centered_gamma_le {θ a s q : ℝ} (hθ : 0 < θ)
    (hq : q < 1) (ha : |s*a/θ| ≤ q) :
    (∫ y : ℝ, exp (s*(a*(y-1))) ∂gammaMeasure θ θ) ≤
      exp ((s^2/(θ*(1-q)))*a^2) := by
  have hsa : s*a < θ := (div_lt_one hθ).mp (((le_abs_self _).trans ha).trans_lt hq)
  have hb : 0 < 1-s*a/θ := sub_pos.mpr ((div_lt_one hθ).mpr hsa)
  rw [integral_exp_centered_gamma hθ hsa, rpow_def_of_pos hb, ← exp_add]
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (neg_log_one_sub_le_of_abs_le hq ha) hθ.le
  have h' := sub_le_sub_right h (s*a)
  convert h' using 1 <;> field_simp [hθ.ne', (sub_pos.mpr hq).ne'] <;> ring

private def seriesCoefficient (ω : Omega) : Bool × ℕ → ℝ :=
  fun i => if i.1 then ω.alphaPlus i.2 else -ω.alphaMinus i.2

private theorem seriesCoefficient_abs_le (ω : Omega) (i : Bool × ℕ) :
    |seriesCoefficient ω i| ≤ max (ω.alphaPlus 0) (ω.alphaMinus 0) := by
  rcases i with ⟨b,k⟩
  cases b
  · simp only [seriesCoefficient, Bool.false_eq_true, ite_false, abs_neg,
      abs_of_nonneg (ω.minus_nonneg k)]
    exact (ω.minus_antitone (Nat.zero_le k)).trans (le_max_right _ _)
  · simp only [seriesCoefficient, ite_true, abs_of_nonneg (ω.plus_nonneg k)]
    exact (ω.plus_antitone (Nat.zero_le k)).trans (le_max_left _ _)

private theorem integrable_exp_signedSeriesTerm (t : PositiveTheta) (ω : Omega) (s q : ℝ)
    (hq : q < 1) (hs : ∀ i, |s*seriesCoefficient ω i/t.val| ≤ q)
    (i : Option (Bool × ℕ)) :
    Integrable (fun u => exp (s*signedSeriesTerm ω i u)) (seriesInputLaw t ω) := by
  have heval := seriesInputLaw_map_eval t ω i
  have hmap : Integrable (fun y : ℝ => exp (s*signedSeriesMap ω i y))
      ((seriesInputLaw t ω).map (fun u => u i)) := by
    rw [heval]
    cases i with
    | none => exact integrable_exp_mul_gaussianReal s
    | some i =>
      exact integrable_exp_centered_gamma t.property
        ((div_lt_one t.property).mp (((le_abs_self _).trans (hs i)).trans_lt hq))
  exact (integrable_map_measure
    (show AEStronglyMeasurable (fun y => exp (s*signedSeriesMap ω i y))
      ((seriesInputLaw t ω).map (fun u => u i)) from hmap.aestronglyMeasurable)
    (measurable_pi_apply i).aemeasurable).mp hmap

private theorem integral_exp_signedSeriesTerm_none (t : PositiveTheta) (ω : Omega) (s : ℝ) :
    (∫ u, exp (s*signedSeriesTerm ω none u) ∂seriesInputLaw t ω) =
      exp (ω.gamma1*s + (ω.gamma2/t.val)*s^2/2) := by
  change (∫ u, exp (s*u none) ∂seriesInputLaw t ω) = _
  rw [← integral_map (μ := seriesInputLaw t ω)
    (φ := fun u : Option (Bool × ℕ) → ℝ => u none) (f := fun y : ℝ => exp (s*y))
    (measurable_pi_apply none).aemeasurable (by fun_prop), seriesInputLaw_map_eval]
  exact congrFun mgf_id_gaussianReal s

private theorem integral_exp_signedSeriesTerm_some_le (t : PositiveTheta) (ω : Omega)
    (s q : ℝ) (hq : q < 1) (hs : ∀ i, |s*seriesCoefficient ω i/t.val| ≤ q)
    (i : Bool × ℕ) :
    (∫ u, exp (s*signedSeriesTerm ω (some i) u) ∂seriesInputLaw t ω) ≤
      exp ((s^2/(t.val*(1-q)))*(seriesCoefficient ω i)^2) := by
  change (∫ u, exp (s*(seriesCoefficient ω i*(u (some i)-1))) ∂seriesInputLaw t ω) ≤ _
  rw [← integral_map (μ := seriesInputLaw t ω)
    (φ := fun u : Option (Bool × ℕ) → ℝ => u (some i))
    (f := fun y : ℝ => exp (s*(seriesCoefficient ω i*(y-1))))
    (measurable_pi_apply (some i)).aemeasurable (by fun_prop), seriesInputLaw_map_eval]
  exact integral_exp_centered_gamma_le t.property hq (hs i)

private theorem integrable_exp_pairedPartialSum_aux (t : PositiveTheta) (ω : Omega)
    (s q : ℝ) (hq : q < 1) (hs : ∀ i, |s*seriesCoefficient ω i/t.val| ≤ q) (n : ℕ) :
    Integrable (fun u => exp (s*pairedPartialSum ω n u)) (seriesInputLaw t ω) := by
  have hi := iIndepFun.precomp (partialSeriesIndex_injective n) (signedSeriesTerm_iIndepFun t ω)
  have h := hi.integrable_exp_mul_sum
    (fun i => measurable_signedSeriesTerm ω (partialSeriesIndex n i))
    (s := Finset.univ) (t := s)
    (fun i _ => integrable_exp_signedSeriesTerm t ω s q hq hs (partialSeriesIndex n i))
  simpa only [Finset.sum_apply, ← pairedPartialSum_eq_sum] using h

private theorem integral_exp_pairedPartialSum_le_aux (t : PositiveTheta) (ω : Omega)
    (s q : ℝ) (hq : q < 1) (hs : ∀ i, |s*seriesCoefficient ω i/t.val| ≤ q) (n : ℕ) :
    (∫ u, exp (s*pairedPartialSum ω n u) ∂seriesInputLaw t ω) ≤
      exp (ω.gamma1*s+(ω.gamma2/t.val)*s^2/2 +
        (s^2/(t.val*(1-q)))*
          ((∑ k : Fin n, (ω.alphaPlus k)^2) + ∑ k : Fin n, (ω.alphaMinus k)^2)) := by
  let K := s^2/(t.val*(1-q))
  let B : Option (Bool × ℕ) → ℝ := fun i => match i with
    | none => ω.gamma1*s+(ω.gamma2/t.val)*s^2/2
    | some i => K*(seriesCoefficient ω i)^2
  have hi := iIndepFun.precomp (partialSeriesIndex_injective n) (signedSeriesTerm_iIndepFun t ω)
  have hmgf := hi.mgf_sum (fun i => measurable_signedSeriesTerm ω (partialSeriesIndex n i)) Finset.univ (t := s)
  have hsum : (∑ i : Option (Fin n ⊕ Fin n), signedSeriesTerm ω (partialSeriesIndex n i)) =
      pairedPartialSum ω n := by
    funext u
    simpa only [Finset.sum_apply] using (pairedPartialSum_eq_sum ω n u).symm
  rw [hsum] at hmgf
  change (∫ u, exp (s*pairedPartialSum ω n u) ∂seriesInputLaw t ω) = _ at hmgf
  rw [hmgf]
  calc
    _ ≤ ∏ i : Option (Fin n ⊕ Fin n), exp (B (partialSeriesIndex n i)) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact integral_nonneg fun _ => (exp_pos _).le
      · intro i _
        change (∫ u, exp (s*signedSeriesTerm ω (partialSeriesIndex n i) u) ∂seriesInputLaw t ω) ≤ _
        cases i with
        | none => exact le_of_eq (integral_exp_signedSeriesTerm_none t ω s)
        | some i =>
          cases i with
          | inl k => exact integral_exp_signedSeriesTerm_some_le t ω s q hq hs (true,k)
          | inr k => exact integral_exp_signedSeriesTerm_some_le t ω s q hq hs (false,k)
    _ = _ := by
      rw [← exp_sum]
      congr 1
      simp only [B, partialSeriesIndex, Fintype.sum_option, Fintype.sum_sum_type,
        seriesCoefficient, ite_true, Bool.false_eq_true, ite_false, neg_sq]
      dsimp [K]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring

private theorem seriesCoefficient_strip (t : PositiveTheta) (ω : Omega) {R s : ℝ}
    (hR : 0 ≤ R) (hs : |s| ≤ R) (i : Bool × ℕ) :
    |s*seriesCoefficient ω i/t.val| ≤ R*max (ω.alphaPlus 0) (ω.alphaMinus 0)/t.val := by
  rw [abs_div, abs_mul, abs_of_pos t.property]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hs (seriesCoefficient_abs_le ω i) (abs_nonneg _) hR) t.property.le

/-- Every signed exponential moment of a paired partial sum exists inside the strip. -/
theorem integrable_exp_pairedPartialSum (t : PositiveTheta) (ω : Omega) {R : ℝ}
    (hR : 0 < R) (hstrip : R*max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val)
    (s : ℝ) (hs : |s| ≤ R) (n : ℕ) :
    Integrable (fun u => exp (s*pairedPartialSum ω n u)) (seriesInputLaw t ω) :=
  integrable_exp_pairedPartialSum_aux t ω s _ ((div_lt_one t.property).mpr hstrip)
    (seriesCoefficient_strip t ω hR.le hs) n

private theorem integral_exp_pairedPartialSum_le (t : PositiveTheta) (ω : Omega) {R : ℝ}
    (hR : 0 < R) (hstrip : R*max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val)
    (s : ℝ) (hs : |s| ≤ R) (n : ℕ) :
    (∫ u, exp (s*pairedPartialSum ω n u) ∂seriesInputLaw t ω) ≤
      exp (R*|ω.gamma1| + (ω.gamma2/t.val)*R^2/2 +
        (R^2/(t.val*(1-R*max (ω.alphaPlus 0) (ω.alphaMinus 0)/t.val)))*
        ((∑' k, (ω.alphaPlus k)^2) + ∑' k, (ω.alphaMinus k)^2)) := by
  let q := R*max (ω.alphaPlus 0) (ω.alphaMinus 0)/t.val
  have hq : q < 1 := (div_lt_one t.property).mpr hstrip
  have hden : 0 < t.val*(1-q) := mul_pos t.property (sub_pos.mpr hq)
  have hs2 : s^2 ≤ R^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hs 2
  apply (integral_exp_pairedPartialSum_le_aux t ω s q hq
    (seriesCoefficient_strip t ω hR.le hs) n).trans (exp_le_exp.mpr ?_)
  apply add_le_add
  · apply add_le_add
    · calc
        ω.gamma1*s ≤ |ω.gamma1*s| := le_abs_self _
        _ = |ω.gamma1| *|s| := abs_mul _ _
        _ ≤ |ω.gamma1| *R := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
        _ = R*|ω.gamma1| := mul_comm _ _
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs2 (div_nonneg ω.gamma2_nonneg t.property.le)) (by norm_num)
  · have hp : (∑ k : Fin n, (ω.alphaPlus k)^2) ≤ ∑' k, (ω.alphaPlus k)^2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (ω.alphaPlus k)^2) n]
      exact ω.plus_sq_summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    have hm : (∑ k : Fin n, (ω.alphaMinus k)^2) ≤ ∑' k, (ω.alphaMinus k)^2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (ω.alphaMinus k)^2) n]
      exact ω.minus_sq_summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    exact mul_le_mul (div_le_div_of_nonneg_right hs2 hden.le) (add_le_add hp hm)
      (by positivity) (div_nonneg (sq_nonneg R) hden.le)

/-- Uniform absolute exponential moments of the actual paired partial sums. -/
theorem uniform_exp_abs_pairedPartialSum (t : PositiveTheta) (ω : Omega) {R : ℝ}
    (hR : 0 < R) (hstrip : R*max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n, Integrable (fun u => exp (R*|pairedPartialSum ω n u|)) (seriesInputLaw t ω)) ∧
      ∀ n, (∫ u, exp (R*|pairedPartialSum ω n u|) ∂seriesInputLaw t ω) ≤ C := by
  let B := exp (R*|ω.gamma1| + (ω.gamma2/t.val)*R^2/2 +
    (R^2/(t.val*(1-R*max (ω.alphaPlus 0) (ω.alphaMinus 0)/t.val)))*
    ((∑' k, (ω.alphaPlus k)^2) + ∑' k, (ω.alphaMinus k)^2))
  have hp n := integrable_exp_pairedPartialSum t ω hR hstrip R (by rw [abs_of_pos hR]) n
  have hm n := integrable_exp_pairedPartialSum t ω hR hstrip (-R) (by rw [abs_neg, abs_of_pos hR]) n
  have hbound (n : ℕ) (u : Option (Bool × ℕ) → ℝ) :
      exp (R*|pairedPartialSum ω n u|) ≤
      exp (R*pairedPartialSum ω n u) + exp (-R*pairedPartialSum ω n u) := by
    by_cases hx : 0 ≤ pairedPartialSum ω n u
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_neg (lt_of_not_ge hx), mul_neg, neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
  have hi n : Integrable (fun u => exp (R*|pairedPartialSum ω n u|)) (seriesInputLaw t ω) := by
    apply ((hp n).add (hm n)).mono'
      (show AEStronglyMeasurable (fun u => exp (R*|pairedPartialSum ω n u|)) _ from
        (show Measurable (fun u => exp (R*|pairedPartialSum ω n u|)) by
          unfold pairedPartialSum centeredTerm; fun_prop).aestronglyMeasurable)
    filter_upwards [] with u
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact hbound n u
  refine ⟨2*B, mul_pos (by norm_num) (exp_pos _), hi, ?_⟩
  intro n
  calc
    _ ≤ ∫ u, (exp (R*pairedPartialSum ω n u)+exp (-R*pairedPartialSum ω n u)) ∂seriesInputLaw t ω :=
      integral_mono_ae (hi n) ((hp n).add (hm n)) (Eventually.of_forall (hbound n))
    _ = _ := integral_add (hp n) (hm n)
    _ ≤ B+B := add_le_add
      (integral_exp_pairedPartialSum_le t ω hR hstrip R (by rw [abs_of_pos hR]) n)
      (integral_exp_pairedPartialSum_le t ω hR hstrip (-R) (by rw [abs_neg, abs_of_pos hR]) n)
    _ = _ := by ring

/-- The law-valued form supplies integrability and a uniform bound together. -/
theorem uniform_exp_abs_pairedPartialSumLaw (t : PositiveTheta) (ω : Omega) {R : ℝ}
    (hR : 0 < R) (hstrip : R*max (ω.alphaPlus 0) (ω.alphaMinus 0) < t.val) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n, Integrable (fun x : ℝ => exp (R*|x|))
        ((seriesInputLaw t ω).map (pairedPartialSum ω n))) ∧
      ∀ n, (∫ x : ℝ, exp (R*|x|) ∂(seriesInputLaw t ω).map (pairedPartialSum ω n)) ≤ C := by
  obtain ⟨C,hC,hi,hb⟩ := uniform_exp_abs_pairedPartialSum t ω hR hstrip
  refine ⟨C,hC,?_,?_⟩
  · intro n
    rw [integrable_map_measure (by fun_prop) (measurable_pairedPartialSum ω n).aemeasurable]
    exact hi n
  · intro n
    rw [integral_map (measurable_pairedPartialSum ω n).aemeasurable (by fun_prop)]
    exact hb n

end OrbitalBeta.Foundations
