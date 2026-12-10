module

public import OrbitalBeta.Foundations.DiagonalMoments
public import OrbitalBeta.Foundations.IndependentSeriesL4
public import OrbitalBeta.Foundations.GaussianFourthMoment
public import OrbitalBeta.Foundations.OVPowerSums

/-! Fourth moments of the actual finite-theta diagonal series and law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology BigOperators ENNReal NNReal
namespace OrbitalBeta.Foundations
open Draft
set_option backward.isDefEq.respectTransparency false
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem integral_cube_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x : ℝ, x^3 ∂gammaMeasure a r) = a*(a+1)*(a+2)/r^3 := by
  rw [integral_pow_gammaMeasure ha hr 3,
    show a+(3:ℕ) = ((a+1)+1)+1 by push_cast; ring,
    Gamma_add_one (by linarith : (a+1)+1 ≠ 0), Gamma_add_one (by linarith : a+1 ≠ 0),
    Gamma_add_one ha.ne']
  field_simp [(Gamma_pos_of_pos ha).ne']
  ring

theorem integral_pow_four_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x : ℝ, x^4 ∂gammaMeasure a r) = a*(a+1)*(a+2)*(a+3)/r^4 := by
  rw [integral_pow_gammaMeasure ha hr 4,
    show a+(4:ℕ) = (((a+1)+1)+1)+1 by push_cast; ring,
    Gamma_add_one (by linarith : ((a+1)+1)+1 ≠ 0),
    Gamma_add_one (by linarith : (a+1)+1 ≠ 0), Gamma_add_one (by linarith : a+1 ≠ 0),
    Gamma_add_one ha.ne']
  field_simp [(Gamma_pos_of_pos ha).ne']
  ring

theorem memLp_four_id_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    MemLp (fun x : ℝ => x) 4 (gammaMeasure a r) :=
  (memLp_four_iff_integrable_pow_four measurable_id.aestronglyMeasurable).mpr
    (integrable_pow_gammaMeasure ha hr 4)

theorem memLp_four_sub_one_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    MemLp (fun x : ℝ => x-1) 4 (gammaMeasure a r) := by
  let : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  exact (memLp_four_id_gammaMeasure ha hr).sub (memLp_const 1)

theorem integral_sub_one_pow_four_normalized_gammaMeasure {θ : ℝ} (hθ : 0 < θ) :
    (∫ x : ℝ, (x-1)^4 ∂gammaMeasure θ θ) = 3/θ^2 + 6/θ^3 := by
  let : IsProbabilityMeasure (gammaMeasure θ θ) := isProbabilityMeasure_gammaMeasure hθ hθ
  have h1 := integrable_id_gammaMeasure hθ hθ
  have h2 := integrable_pow_gammaMeasure hθ hθ 2
  have h3 := integrable_pow_gammaMeasure hθ hθ 3
  have h4 := integrable_pow_gammaMeasure hθ hθ 4
  have h43 : Integrable (fun x : ℝ => x^4 - 4*x^3) (gammaMeasure θ θ) := h4.sub (h3.const_mul 4)
  have h432 : Integrable (fun x : ℝ => x^4 - 4*x^3 + 6*x^2) (gammaMeasure θ θ) := h43.add (h2.const_mul 6)
  have h4321 : Integrable (fun x : ℝ => x^4 - 4*x^3 + 6*x^2 - 4*x) (gammaMeasure θ θ) := h432.sub (h1.const_mul 4)
  rw [show (fun x : ℝ => (x-1)^4) = (fun x : ℝ => x^4-4*x^3+6*x^2-4*x+1) by funext x; ring,
    integral_add h4321 (integrable_const 1), integral_sub h432 (h1.const_mul 4),
    integral_add h43 (h2.const_mul 6), integral_sub h4 (h3.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_pow_four_gammaMeasure hθ hθ, integral_cube_gammaMeasure hθ hθ,
    integral_sq_gammaMeasure hθ hθ, integral_id_normalized_gammaMeasure hθ]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

theorem memLp_four_centeredTerm (t : PositiveTheta) (ω : Omega) (sign : Bool) (k : ℕ) :
    MemLp (fun u => centeredTerm ω u sign k) 4 (seriesInputLaw t ω) := by
  have hg : MemLp (fun x : ℝ => x-1) 4
      ((seriesInputLaw t ω).map (fun u => u (some (sign,k)))) := by
    rw [seriesInputLaw_map_eval_some]
    exact memLp_four_sub_one_gammaMeasure t.property t.property
  exact (hg.comp_of_map (measurable_pi_apply (some (sign,k))).aemeasurable).const_mul _

theorem integral_pow_four_centeredTerm (t : PositiveTheta) (ω : Omega) (sign : Bool) (k : ℕ) :
    (∫ u, (centeredTerm ω u sign k)^4 ∂seriesInputLaw t ω) =
      (if sign then ω.alphaPlus k else ω.alphaMinus k)^4 * (3/t.val^2+6/t.val^3) := by
  have hm : (∫ u, (u (some (sign,k))-1)^4 ∂seriesInputLaw t ω) = 3/t.val^2+6/t.val^3 := by
    rw [← integral_map (μ := seriesInputLaw t ω)
      (φ := fun u : Option (Bool × ℕ) → ℝ => u (some (sign,k)))
      (f := fun x : ℝ => (x-1)^4) (measurable_pi_apply (some (sign,k))).aemeasurable
      ((measurable_id.sub_const 1).pow_const 4).aestronglyMeasurable,
      seriesInputLaw_map_eval_some]
    exact integral_sub_one_pow_four_normalized_gammaMeasure t.property
  simp only [centeredTerm, mul_pow]
  rw [integral_const_mul, hm]

def centeredSeriesMap (ω : Omega) (i : Option (Bool × ℕ)) (y : ℝ) : ℝ :=
  match i with
  | none => y-ω.gamma1
  | some p => signedSeriesMap ω (some p) y

def centeredSeriesTerm (ω : Omega) (i : Option (Bool × ℕ))
    (u : Option (Bool × ℕ) → ℝ) : ℝ := centeredSeriesMap ω i (u i)

theorem measurable_centeredSeriesMap (ω : Omega) (i : Option (Bool × ℕ)) :
    Measurable (centeredSeriesMap ω i) := by
  cases i with
  | none => exact measurable_id.sub_const _
  | some p =>
    change Measurable (signedSeriesMap ω (some p))
    exact measurable_signedSeriesMap ω (some p)

theorem measurable_centeredSeriesTerm (ω : Omega) (i : Option (Bool × ℕ)) :
    Measurable (centeredSeriesTerm ω i) :=
  (measurable_centeredSeriesMap ω i).comp (measurable_pi_apply i)

theorem centeredSeriesTerm_iIndepFun (t : PositiveTheta) (ω : Omega) :
    iIndepFun (centeredSeriesTerm ω) (seriesInputLaw t ω) :=
  (seriesInputLaw_iIndepFun t ω).comp (centeredSeriesMap ω) (measurable_centeredSeriesMap ω)

theorem memLp_four_centeredSeriesTerm (t : PositiveTheta) (ω : Omega) (i : Option (Bool × ℕ)) :
    MemLp (centeredSeriesTerm ω i) 4 (seriesInputLaw t ω) := by
  cases i with
  | none =>
    have h : MemLp (fun x : ℝ => x-ω.gamma1) 4
        ((seriesInputLaw t ω).map (fun u => u none)) := by
      rw [seriesInputLaw_map_eval]
      exact memLp_four_sub_mean_gaussianReal _ _
    exact h.comp_of_map (measurable_pi_apply none).aemeasurable
  | some p =>
    obtain ⟨b,k⟩ := p
    cases b
    · have he : centeredSeriesTerm ω (some (false,k)) = -(fun u => centeredTerm ω u false k) := by
        funext u
        simp [centeredSeriesTerm, centeredSeriesMap, signedSeriesMap, centeredTerm]
      rw [he]
      exact (memLp_four_centeredTerm t ω false k).neg
    · exact memLp_four_centeredTerm t ω true k

theorem integral_centeredSeriesTerm (t : PositiveTheta) (ω : Omega) (i : Option (Bool × ℕ)) :
    (∫ u, centeredSeriesTerm ω i u ∂seriesInputLaw t ω) = 0 := by
  cases i with
  | none =>
    change (∫ u, u none-ω.gamma1 ∂seriesInputLaw t ω) = 0
    rw [integral_sub ((memLp_two_gaussianCoordinate t ω).integrable (by norm_num)) (integrable_const _),
      integral_gaussianCoordinate]
    simp
  | some p =>
    obtain ⟨b,k⟩ := p
    cases b
    · change (∫ u, -ω.alphaMinus k*(u (some (false,k))-1) ∂seriesInputLaw t ω) = 0
      simp_rw [neg_mul]
      rw [integral_neg]
      have h := integral_centeredTerm t ω false k
      simpa only [centeredTerm, Bool.false_eq_true, ite_false, neg_eq_zero] using h
    · exact integral_centeredTerm t ω true k

def centeredSeriesVariance (t : PositiveTheta) (ω : Omega) : Option (Bool × ℕ) → ℝ
  | none => ω.gamma2/t.val
  | some (b,k) => (if b then ω.alphaPlus k else ω.alphaMinus k)^2/t.val

def centeredSeriesExcess (t : PositiveTheta) (ω : Omega) : Option (Bool × ℕ) → ℝ
  | none => 0
  | some (b,k) => 6*(if b then ω.alphaPlus k else ω.alphaMinus k)^4/t.val^3

theorem integral_sq_centeredSeriesTerm (t : PositiveTheta) (ω : Omega) (i : Option (Bool × ℕ)) :
    (∫ u, (centeredSeriesTerm ω i u)^2 ∂seriesInputLaw t ω) = centeredSeriesVariance t ω i := by
  cases i with
  | none =>
    have hv := variance_eq_integral (μ := seriesInputLaw t ω)
      (X := fun u : Option (Bool × ℕ) → ℝ => u none) (measurable_pi_apply none).aemeasurable
    rw [integral_gaussianCoordinate, variance_gaussianCoordinate] at hv
    exact hv.symm
  | some p =>
    obtain ⟨b,k⟩ := p
    cases b
    · simpa only [centeredSeriesTerm, centeredSeriesMap, signedSeriesMap, centeredTerm,
        Bool.false_eq_true, ite_false, neg_mul, neg_sq, centeredSeriesVariance] using integral_sq_centeredTerm t ω false k
    · exact integral_sq_centeredTerm t ω true k

theorem integral_pow_four_centeredSeriesTerm (t : PositiveTheta) (ω : Omega) (i : Option (Bool × ℕ)) :
    (∫ u, (centeredSeriesTerm ω i u)^4 ∂seriesInputLaw t ω) =
      3*(centeredSeriesVariance t ω i)^2 + centeredSeriesExcess t ω i := by
  cases i with
  | none =>
    change (∫ u, (u none-ω.gamma1)^4 ∂seriesInputLaw t ω) = 3*(ω.gamma2/t.val)^2+0
    rw [← integral_map (μ := seriesInputLaw t ω) (φ := fun u => u none)
      (f := fun x : ℝ => (x-ω.gamma1)^4) (measurable_pi_apply none).aemeasurable
      ((measurable_id.sub_const _).pow_const 4).aestronglyMeasurable, seriesInputLaw_map_eval]
    exact (integral_sub_mean_pow_four_gaussianReal _ _).trans (by change 3*(ω.gamma2/t.val)^2 = _; ring)
  | some p =>
    obtain ⟨b,k⟩ := p
    have he (u : Option (Bool × ℕ) → ℝ) :
        (centeredSeriesTerm ω (some (b,k)) u)^4 = (centeredTerm ω u b k)^4 := by
      cases b <;> simp only [centeredSeriesTerm, centeredSeriesMap, signedSeriesMap,
        centeredTerm, Bool.false_eq_true, ite_false, ite_true]; ring
    simp_rw [he]
    rw [integral_pow_four_centeredTerm]
    simp only [centeredSeriesVariance, centeredSeriesExcess]
    field_simp

def partialSecondMass (ω : Omega) (n : ℕ) : ℝ :=
  ω.gamma2 + (∑ k ∈ Finset.range n, (ω.alphaPlus k)^2) + ∑ k ∈ Finset.range n, (ω.alphaMinus k)^2

def partialFourthMass (ω : Omega) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, (ω.alphaPlus k)^4) + ∑ k ∈ Finset.range n, (ω.alphaMinus k)^4

theorem centered_pairedPartialSum_eq_sum (ω : Omega) (n : ℕ) (u : Option (Bool × ℕ) → ℝ) :
    pairedPartialSum ω n u - ω.gamma1 =
      ∑ i : Option (Fin n ⊕ Fin n), centeredSeriesTerm ω (partialSeriesIndex n i) u := by
  simp only [pairedPartialSum, Fintype.sum_option, Fintype.sum_sum_type,
    centeredSeriesTerm, centeredSeriesMap, partialSeriesIndex, signedSeriesMap, centeredTerm,
    Bool.false_eq_true, ite_false, ite_true, neg_mul, Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ω.alphaPlus k*(u (some (true,k))-1)) n,
    Fin.sum_univ_eq_sum_range (fun k => ω.alphaMinus k*(u (some (false,k))-1)) n]
  ring

theorem sum_centeredSeriesVariance_partial (t : PositiveTheta) (ω : Omega) (n : ℕ) :
    (∑ i : Option (Fin n ⊕ Fin n), centeredSeriesVariance t ω (partialSeriesIndex n i)) =
      partialSecondMass ω n/t.val := by
  simp only [Fintype.sum_option, Fintype.sum_sum_type, centeredSeriesVariance,
    partialSeriesIndex, Bool.false_eq_true, ite_false, ite_true]
  rw [Fin.sum_univ_eq_sum_range (fun k => (ω.alphaPlus k)^2/t.val) n,
    Fin.sum_univ_eq_sum_range (fun k => (ω.alphaMinus k)^2/t.val) n,
    ← Finset.sum_div, ← Finset.sum_div]
  unfold partialSecondMass
  ring

theorem sum_centeredSeriesExcess_partial (t : PositiveTheta) (ω : Omega) (n : ℕ) :
    (∑ i : Option (Fin n ⊕ Fin n), centeredSeriesExcess t ω (partialSeriesIndex n i)) =
      6*partialFourthMass ω n/t.val^3 := by
  simp only [Fintype.sum_option, Fintype.sum_sum_type, centeredSeriesExcess,
    partialSeriesIndex, Bool.false_eq_true, ite_false, ite_true, zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun k => 6*(ω.alphaPlus k)^4/t.val^3) n,
    Fin.sum_univ_eq_sum_range (fun k => 6*(ω.alphaMinus k)^4/t.val^3) n,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold partialFourthMass
  ring

theorem memLp_four_centered_pairedPartialSum (t : PositiveTheta) (ω : Omega) (n : ℕ) :
    MemLp (fun u => pairedPartialSum ω n u-ω.gamma1) 4 (seriesInputLaw t ω) := by
  have he : (fun u => pairedPartialSum ω n u-ω.gamma1) =
      (fun u => ∑ i : Option (Fin n ⊕ Fin n), centeredSeriesTerm ω (partialSeriesIndex n i) u) :=
    funext (centered_pairedPartialSum_eq_sum ω n)
  rw [he]
  exact memLp_finsetSum _ (fun i _ => memLp_four_centeredSeriesTerm t ω _)

theorem integral_pow_four_centered_pairedPartialSum (t : PositiveTheta) (ω : Omega) (n : ℕ) :
    (∫ u, (pairedPartialSum ω n u-ω.gamma1)^4 ∂seriesInputLaw t ω) =
      3*(partialSecondMass ω n/t.val)^2 + 6*partialFourthMass ω n/t.val^3 := by
  simp_rw [centered_pairedPartialSum_eq_sum]
  rw [integral_pow_four_finset_sum_of_independent_centered
    (fun i => measurable_centeredSeriesTerm ω (partialSeriesIndex n i))
    (fun i => memLp_four_centeredSeriesTerm t ω (partialSeriesIndex n i))
    (fun i => integral_centeredSeriesTerm t ω (partialSeriesIndex n i))
    (iIndepFun.precomp (partialSeriesIndex_injective n) (centeredSeriesTerm_iIndepFun t ω))]
  simp only [integral_sq_centeredSeriesTerm, integral_pow_four_centeredSeriesTerm,
    add_sub_cancel_left, sum_centeredSeriesVariance_partial, sum_centeredSeriesExcess_partial]

theorem partialSecondMass_nonneg (ω : Omega) (n : ℕ) : 0 ≤ partialSecondMass ω n := by
  unfold partialSecondMass
  exact add_nonneg (add_nonneg ω.gamma2_nonneg (Finset.sum_nonneg (fun k _ => sq_nonneg _)))
    (Finset.sum_nonneg (fun k _ => sq_nonneg _))

theorem partialSecondMass_le_delta (ω : Omega) (n : ℕ) : partialSecondMass ω n ≤ ω.delta := by
  have hp := ω.plus_sq_summable.sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _)
  have hm := ω.minus_sq_summable.sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _)
  unfold partialSecondMass Omega.delta
  linarith

def fourthMass (ω : Omega) : ℝ := (∑' k, (ω.alphaPlus k)^4) + ∑' k, (ω.alphaMinus k)^4

theorem fourthMass_nonneg (ω : Omega) : 0 ≤ fourthMass ω := by
  unfold fourthMass
  exact add_nonneg (tsum_nonneg (fun k => by positivity)) (tsum_nonneg (fun k => by positivity))

theorem partialFourthMass_le (ω : Omega) (n : ℕ) : partialFourthMass ω n ≤ fourthMass ω := by
  have hp := (summable_alphaPlus_pow ω (by norm_num : 2 ≤ 4)).sum_le_tsum
    (Finset.range n) (fun _ _ => by positivity)
  have hm := (summable_alphaMinus_pow ω (by norm_num : 2 ≤ 4)).sum_le_tsum
    (Finset.range n) (fun _ _ => by positivity)
  exact add_le_add hp hm

theorem integral_pow_four_centered_pairedPartialSum_le (t : PositiveTheta) (ω : Omega) (n : ℕ) :
    (∫ u, (pairedPartialSum ω n u-ω.gamma1)^4 ∂seriesInputLaw t ω) ≤
      3*(ω.delta/t.val)^2+6*fourthMass ω/t.val^3 := by
  rw [integral_pow_four_centered_pairedPartialSum]
  have hv := pow_le_pow_left₀ (div_nonneg (partialSecondMass_nonneg ω n) t.property.le)
    (div_le_div_of_nonneg_right (partialSecondMass_le_delta ω n) t.property.le) 2
  have hk := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (partialFourthMass_le ω n) (by norm_num : (0:ℝ) ≤ 6))
    (pow_nonneg t.property.le 3)
  linarith

theorem memLp_four_centered_seriesValue_and_bound (t : PositiveTheta) (ω : Omega) :
    MemLp (fun u => seriesValue ω u-ω.gamma1) 4 (seriesInputLaw t ω) ∧
    (∫ u, (seriesValue ω u-ω.gamma1)^4 ∂seriesInputLaw t ω) ≤
      3*(ω.delta/t.val)^2+6*fourthMass ω/t.val^3 := by
  apply memLp_four_and_integral_le_of_ae_tendsto
    (fun n => memLp_four_centered_pairedPartialSum t ω n)
    ((measurable_seriesValue ω).sub_const _).aestronglyMeasurable
    (add_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num) (fourthMass_nonneg ω))
      (pow_nonneg t.property.le 3)))
    (fun n => integral_pow_four_centered_pairedPartialSum_le t ω n)
  filter_upwards [ae_tendsto_pairedPartialSum t ω] with u hu
  exact hu.sub_const ω.gamma1

theorem memLp_four_seriesValue (t : PositiveTheta) (ω : Omega) :
    MemLp (seriesValue ω) 4 (seriesInputLaw t ω) := by
  have h := (memLp_four_centered_seriesValue_and_bound t ω).1.add (memLp_const ω.gamma1)
  convert h using 1
  funext u
  simp

theorem integral_pow_four_centered_seriesValue_le (t : PositiveTheta) (ω : Omega) :
    (∫ u, (seriesValue ω u-ω.gamma1)^4 ∂seriesInputLaw t ω) ≤
      3*(ω.delta/t.val)^2+6*fourthMass ω/t.val^3 :=
  (memLp_four_centered_seriesValue_and_bound t ω).2

theorem memLp_four_id_finiteDiagonalLaw (t : PositiveTheta) (ω : Omega) :
    MemLp id 4 (finiteDiagonalLaw t ω) := by
  unfold finiteDiagonalLaw
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_seriesValue ω).aemeasurable).mpr (memLp_four_seriesValue t ω)

theorem integral_pow_four_centered_finiteDiagonalLaw_le (t : PositiveTheta) (ω : Omega) :
    (∫ x : ℝ, (x-ω.gamma1)^4 ∂finiteDiagonalLaw t ω) ≤
      3*(ω.delta/t.val)^2+6*fourthMass ω/t.val^3 := by
  rw [finiteDiagonalLaw, integral_map (μ := seriesInputLaw t ω)
    (f := fun x : ℝ => (x-ω.gamma1)^4) (measurable_seriesValue ω).aemeasurable
    ((measurable_id.sub_const _).pow_const 4).aestronglyMeasurable]
  exact integral_pow_four_centered_seriesValue_le t ω

def tailSeriesIndex (n r : ℕ) : Fin r ⊕ Fin r → Option (Bool × ℕ)
  | .inl k => some (true,k.val+n)
  | .inr k => some (false,k.val+n)

theorem tailSeriesIndex_injective (n r : ℕ) : Function.Injective (tailSeriesIndex n r) := by
  intro i j hij
  cases i <;> cases j <;> simp_all [tailSeriesIndex, Fin.ext_iff]

def secondTailMass (ω : Omega) (n : ℕ) : ℝ :=
  (∑' k, (ω.alphaPlus (k+n))^2) + ∑' k, (ω.alphaMinus (k+n))^2

def fourthTailMass (ω : Omega) (n : ℕ) : ℝ :=
  (∑' k, (ω.alphaPlus (k+n))^4) + ∑' k, (ω.alphaMinus (k+n))^4

theorem pairedPartialSum_sub_eq_tail_sum (ω : Omega) (n r : ℕ) (u : Option (Bool × ℕ) → ℝ) :
    pairedPartialSum ω (n+r) u - pairedPartialSum ω n u =
      ∑ i : Fin r ⊕ Fin r, centeredSeriesTerm ω (tailSeriesIndex n r i) u := by
  simp only [pairedPartialSum, Finset.sum_range_add, Fintype.sum_sum_type,
    centeredSeriesTerm, centeredSeriesMap, signedSeriesMap, tailSeriesIndex,
    Bool.false_eq_true, ite_false, ite_true, neg_mul, Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => ω.alphaPlus (k+n)*(u (some (true,k+n))-1)) r,
    Fin.sum_univ_eq_sum_range (fun k => ω.alphaMinus (k+n)*(u (some (false,k+n))-1)) r]
  simp only [centeredTerm, ite_true, Bool.false_eq_true, ite_false, Nat.add_comm n]
  ring

theorem integral_pow_four_pairedPartialSum_sub_le (t : PositiveTheta) (ω : Omega) (n r : ℕ) :
    (∫ u, (pairedPartialSum ω (n+r) u-pairedPartialSum ω n u)^4 ∂seriesInputLaw t ω) ≤
      3*(secondTailMass ω n/t.val)^2+6*fourthTailMass ω n/t.val^3 := by
  have hp2 := (summable_nat_add_iff n).mpr ω.plus_sq_summable
  have hm2 := (summable_nat_add_iff n).mpr ω.minus_sq_summable
  have hp4 := (summable_nat_add_iff n).mpr (summable_alphaPlus_pow ω (by norm_num : 2 ≤ 4))
  have hm4 := (summable_nat_add_iff n).mpr (summable_alphaMinus_pow ω (by norm_num : 2 ≤ 4))
  have hV : (∑ i : Fin r ⊕ Fin r, centeredSeriesVariance t ω (tailSeriesIndex n r i)) ≤ secondTailMass ω n/t.val := by
    simp only [Fintype.sum_sum_type, centeredSeriesVariance, tailSeriesIndex,
      Bool.false_eq_true, ite_false, ite_true]
    rw [Fin.sum_univ_eq_sum_range (fun k => (ω.alphaPlus (k+n))^2/t.val) r,
      Fin.sum_univ_eq_sum_range (fun k => (ω.alphaMinus (k+n))^2/t.val) r,
      ← Finset.sum_div, ← Finset.sum_div, ← add_div]
    exact div_le_div_of_nonneg_right (add_le_add
      (hp2.sum_le_tsum _ (fun _ _ => sq_nonneg _))
      (hm2.sum_le_tsum _ (fun _ _ => sq_nonneg _))) t.property.le
  have hK : (∑ i : Fin r ⊕ Fin r, centeredSeriesExcess t ω (tailSeriesIndex n r i)) ≤ 6*fourthTailMass ω n/t.val^3 := by
    simp only [Fintype.sum_sum_type, centeredSeriesExcess, tailSeriesIndex,
      Bool.false_eq_true, ite_false, ite_true]
    rw [Fin.sum_univ_eq_sum_range (fun k => 6*(ω.alphaPlus (k+n))^4/t.val^3) r,
      Fin.sum_univ_eq_sum_range (fun k => 6*(ω.alphaMinus (k+n))^4/t.val^3) r,
      ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, ← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
      (hp4.sum_le_tsum _ (fun _ _ => by positivity))
      (hm4.sum_le_tsum _ (fun _ _ => by positivity))) (by norm_num)) (pow_nonneg t.property.le 3)
  simp_rw [pairedPartialSum_sub_eq_tail_sum]
  rw [integral_pow_four_finset_sum_of_independent_centered
    (fun i => measurable_centeredSeriesTerm ω (tailSeriesIndex n r i))
    (fun i => memLp_four_centeredSeriesTerm t ω (tailSeriesIndex n r i))
    (fun i => integral_centeredSeriesTerm t ω (tailSeriesIndex n r i))
    (iIndepFun.precomp (tailSeriesIndex_injective n r) (centeredSeriesTerm_iIndepFun t ω))]
  simp only [integral_sq_centeredSeriesTerm, integral_pow_four_centeredSeriesTerm, add_sub_cancel_left]
  have hn : 0 ≤ ∑ i : Fin r ⊕ Fin r, centeredSeriesVariance t ω (tailSeriesIndex n r i) := by
    apply Finset.sum_nonneg
    intro i _
    cases i <;> exact div_nonneg (sq_nonneg _) t.property.le
  nlinarith [pow_le_pow_left₀ hn hV 2]

theorem integral_pow_four_seriesValue_sub_le (t : PositiveTheta) (ω : Omega) (n : ℕ) :
    (∫ u, (seriesValue ω u-pairedPartialSum ω n u)^4 ∂seriesInputLaw t ω) ≤
      3*(secondTailMass ω n/t.val)^2+6*fourthTailMass ω n/t.val^3 := by
  apply (memLp_four_and_integral_le_of_ae_tendsto
    (f := fun r u => pairedPartialSum ω (n+r) u-pairedPartialSum ω n u)
    (fun r => by
      have h := (memLp_four_centered_pairedPartialSum t ω (n+r)).sub
        (memLp_four_centered_pairedPartialSum t ω n)
      convert h using 1
      funext u
      simp)
    ((measurable_seriesValue ω).sub (measurable_pairedPartialSum ω n)).aestronglyMeasurable
    (add_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (tsum_nonneg (fun k => by positivity)) (tsum_nonneg (fun k => by positivity))))
      (pow_nonneg t.property.le 3)))
    (fun r => integral_pow_four_pairedPartialSum_sub_le t ω n r) ?_).2
  filter_upwards [ae_tendsto_pairedPartialSum t ω] with u hu
  exact (hu.comp (by simpa only [Nat.add_comm] using tendsto_add_atTop_nat n)).sub_const _

theorem tendsto_secondTailMass (ω : Omega) : Tendsto (secondTailMass ω) atTop (𝓝 0) := by
  have he (n : ℕ) : secondTailMass ω n =
      ((∑' k, (ω.alphaPlus k)^2) - ∑ k ∈ Finset.range n, (ω.alphaPlus k)^2) +
      ((∑' k, (ω.alphaMinus k)^2) - ∑ k ∈ Finset.range n, (ω.alphaMinus k)^2) := by
    rw [secondTailMass, ← ω.plus_sq_summable.sum_add_tsum_nat_add n,
      ← ω.minus_sq_summable.sum_add_tsum_nat_add n]
    ring
  change Tendsto (fun n => secondTailMass ω n) atTop (𝓝 0)
  simp_rw [he]
  convert (tendsto_const_nhds.sub ω.plus_sq_summable.hasSum.tendsto_sum_nat).add
    (tendsto_const_nhds.sub ω.minus_sq_summable.hasSum.tendsto_sum_nat) using 1; simp

theorem tendsto_fourthTailMass (ω : Omega) : Tendsto (fourthTailMass ω) atTop (𝓝 0) := by
  have hp := summable_alphaPlus_pow ω (by norm_num : 2 ≤ 4)
  have hm := summable_alphaMinus_pow ω (by norm_num : 2 ≤ 4)
  have he (n : ℕ) : fourthTailMass ω n =
      ((∑' k, (ω.alphaPlus k)^4) - ∑ k ∈ Finset.range n, (ω.alphaPlus k)^4) +
      ((∑' k, (ω.alphaMinus k)^4) - ∑ k ∈ Finset.range n, (ω.alphaMinus k)^4) := by
    rw [fourthTailMass, ← hp.sum_add_tsum_nat_add n, ← hm.sum_add_tsum_nat_add n]
    ring
  change Tendsto (fun n => fourthTailMass ω n) atTop (𝓝 0)
  simp_rw [he]
  convert (tendsto_const_nhds.sub hp.hasSum.tendsto_sum_nat).add
    (tendsto_const_nhds.sub hm.hasSum.tendsto_sum_nat) using 1; simp

theorem tendsto_eLpNorm_four_pairedPartialSum (t : PositiveTheta) (ω : Omega) :
    Tendsto (fun n => eLpNorm ((pairedPartialSum ω n) - seriesValue ω) 4 (seriesInputLaw t ω)) atTop (𝓝 0) := by
  have hb := ENNReal.tendsto_ofReal (((((tendsto_secondTailMass ω).div_const t.val).pow 2).const_mul 3).add
    (((tendsto_fourthTailMass ω).const_mul 6).div_const (t.val^3))).sqrt.sqrt
  have hb' : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (Real.sqrt
      (3*(secondTailMass ω n/t.val)^2+6*fourthTailMass ω n/t.val^3)))) atTop (𝓝 0) := by simpa using hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb' (fun _ => zero_le)
  intro n
  dsimp only
  rw [eLpNorm_sub_comm]
  have hp : MemLp (pairedPartialSum ω n) 4 (seriesInputLaw t ω) := by
    have h := (memLp_four_centered_pairedPartialSum t ω n).add (memLp_const ω.gamma1)
    convert h using 1
    funext u
    simp
  exact eLpNorm_four_le_of_integral_pow_four_le
    ((memLp_four_seriesValue t ω).sub hp) (integral_pow_four_seriesValue_sub_le t ω n)

theorem tendsto_partialSecondMass (ω : Omega) : Tendsto (partialSecondMass ω) atTop (𝓝 ω.delta) := by
  have h := ((tendsto_const_nhds (x := ω.gamma2)).add ω.plus_sq_summable.hasSum.tendsto_sum_nat).add
    ω.minus_sq_summable.hasSum.tendsto_sum_nat
  change Tendsto (fun n => partialSecondMass ω n) atTop (𝓝 ω.delta)
  simpa only [partialSecondMass, Omega.delta, add_assoc] using h

theorem tendsto_partialFourthMass (ω : Omega) : Tendsto (partialFourthMass ω) atTop (𝓝 (fourthMass ω)) :=
  (summable_alphaPlus_pow ω (by norm_num : 2 ≤ 4)).hasSum.tendsto_sum_nat.add
    (summable_alphaMinus_pow ω (by norm_num : 2 ≤ 4)).hasSum.tendsto_sum_nat

theorem integral_pow_four_centered_seriesValue (t : PositiveTheta) (ω : Omega) :
    (∫ u, (seriesValue ω u-ω.gamma1)^4 ∂seriesInputLaw t ω) =
      3*(ω.delta/t.val)^2+6*fourthMass ω/t.val^3 := by
  have hf := memLp_four_centered_pairedPartialSum t ω
  have hg := (memLp_four_centered_seriesValue_and_bound t ω).1
  have hnorm : Tendsto (fun n => eLpNorm
      ((fun u => pairedPartialSum ω n u-ω.gamma1) - (fun u => seriesValue ω u-ω.gamma1))
      4 (seriesInputLaw t ω)) atTop (𝓝 0) := by
    convert tendsto_eLpNorm_four_pairedPartialSum t ω using 1
    funext n
    congr 1
    funext u
    simp
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf _ hg).mpr hnorm
  have hI : Tendsto (fun n => ∫ u, (pairedPartialSum ω n u-ω.gamma1)^4 ∂seriesInputLaw t ω)
      atTop (𝓝 (∫ u, (seriesValue ω u-ω.gamma1)^4 ∂seriesInputLaw t ω)) := by
    simpa only [norm_toLp_four_pow] using ht.norm.pow 4
  have hC := ((((tendsto_partialSecondMass ω).div_const t.val).pow 2).const_mul 3).add
    (((tendsto_partialFourthMass ω).const_mul 6).div_const (t.val^3))
  exact tendsto_nhds_unique hI (by simpa only [integral_pow_four_centered_pairedPartialSum] using hC)

theorem integral_pow_four_centered_finiteDiagonalLaw (t : PositiveTheta) (ω : Omega) :
    (∫ x : ℝ, (x-ω.gamma1)^4 ∂finiteDiagonalLaw t ω) =
      3*(ω.delta/t.val)^2+6*fourthMass ω/t.val^3 := by
  rw [finiteDiagonalLaw, integral_map (μ := seriesInputLaw t ω)
    (f := fun x : ℝ => (x-ω.gamma1)^4) (measurable_seriesValue ω).aemeasurable
    ((measurable_id.sub_const _).pow_const 4).aestronglyMeasurable]
  exact integral_pow_four_centered_seriesValue t ω

theorem partialFourthMass_le_partialSecondMass_sq (ω : Omega) (n : ℕ) :
    partialFourthMass ω n ≤ (partialSecondMass ω n)^2 := by
  have hp := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range n)
    (f := fun k => (ω.alphaPlus k)^2) (fun k _ => sq_nonneg (ω.alphaPlus k))
  have hm := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range n)
    (f := fun k => (ω.alphaMinus k)^2) (fun k _ => sq_nonneg (ω.alphaMinus k))
  have hp0 : 0 ≤ ∑ k ∈ Finset.range n, (ω.alphaPlus k)^2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hm0 : 0 ≤ ∑ k ∈ Finset.range n, (ω.alphaMinus k)^2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hpow (x : ℝ) : (x^2)^2=x^4 := by ring
  simp_rw [hpow] at hp hm
  unfold partialFourthMass partialSecondMass
  nlinarith [mul_nonneg hp0 hm0, mul_nonneg ω.gamma2_nonneg hp0,
    mul_nonneg ω.gamma2_nonneg hm0, sq_nonneg ω.gamma2]

theorem fourthMass_le_delta_sq (ω : Omega) : fourthMass ω ≤ ω.delta^2 := by
  apply le_of_tendsto (tendsto_partialFourthMass ω)
  apply Eventually.of_forall
  intro n
  exact (partialFourthMass_le_partialSecondMass_sq ω n).trans
    (pow_le_pow_left₀ (partialSecondMass_nonneg ω n) (partialSecondMass_le_delta ω n) 2)

theorem integral_pow_four_centered_finiteDiagonalLaw_le_variance_sq (t : PositiveTheta) (ω : Omega) :
    (∫ x : ℝ, (x-ω.gamma1)^4 ∂finiteDiagonalLaw t ω) ≤
      (3+6/t.val)*(ω.delta/t.val)^2 := by
  rw [integral_pow_four_centered_finiteDiagonalLaw]
  calc
    3*(ω.delta/t.val)^2+6*fourthMass ω/t.val^3 ≤
        3*(ω.delta/t.val)^2+6*ω.delta^2/t.val^3 := by
      gcongr
      · exact pow_nonneg t.property.le 3
      · exact fourthMass_le_delta_sq ω
    _ = _ := by field_simp [t.property.ne']

end OrbitalBeta.Foundations
