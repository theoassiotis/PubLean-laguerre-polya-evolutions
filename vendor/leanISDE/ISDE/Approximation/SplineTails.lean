import ISDE.Approximation.SplineIntegration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The scalar tail integral and adjacent-window subtraction in Olshanski,
arXiv:1302.7116v1, Lemma 2.2 and Theorem 3.3, (8) and (23)–(25). -/

open Filter Finset MeasureTheory Set
open scoped BigOperators

namespace ISDE.Approximation

private theorem truncatedPower_eq_indicator (a : ℝ) (q : ℕ) :
    truncatedPower a q = (Iio a).indicator (fun x => (a-x)^q) := by
  funext x
  by_cases hx : x < a <;> simp [truncatedPower, hx]

private theorem integrableOn_truncatedPower_tail (a y : ℝ) (q : ℕ) :
    IntegrableOn (truncatedPower a q) (Ioi y) := by
  rw [truncatedPower_eq_indicator, IntegrableOn, integrable_indicator_iff measurableSet_Iio]
  change Integrable (fun x : ℝ => (a-x)^q) ((volume.restrict (Ioi y)).restrict (Iio a))
  rw [Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
  exact ((continuous_const.sub continuous_id).pow q).continuousOn.integrableOn_compact
    isCompact_Icc |>.mono_set Ioo_subset_Icc_self

theorem integral_tail_truncatedPower (a y : ℝ) (q : ℕ) :
    (∫ x in Ioi y, truncatedPower a q x) = truncatedPower a (q+1) y / (q+1 : ℝ) := by
  rw [truncatedPower_eq_indicator, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
  by_cases h : y < a
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^q) a, sub_self, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero, truncatedPower, ite_eq_left h]
  · simp [Set.Ioo_eq_empty h, truncatedPower, h]

variable {ι : Type*} [DecidableEq ι]

/-- The upper tail of a finite explicit spline is a divided difference
of the next truncated power. This is Olshanski's equation (8). -/
theorem integral_tail_explicitSpline (s : Finset ι) (b : ι → ℝ)
    (hs : 2 ≤ s.card) (y : ℝ) :
    (∫ x in Ioi y, explicitSpline s b x) =
      ∑ i ∈ s, truncatedPower (b i) (s.card-1) y / splineDenominator s b i := by
  simp only [explicitSpline, integral_const_mul]
  rw [integral_finsetSum s (fun i _ => (integrableOn_truncatedPower_tail (b i) y _).div_const _),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_div, integral_tail_truncatedPower,
    show s.card-2+1 = s.card-1 by omega,
    show ((s.card-2 : ℕ) : ℝ) + 1 = ((s.card-1 : ℕ) : ℝ) by
      exact_mod_cast (show s.card-2+1 = s.card-1 by omega)]
  have hne : ((s.card-1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_div, ← mul_div_assoc, mul_div_mul_left _ _ hne]

/-- Removing the two endpoints of a window gives neighboring tails.
Their difference contributes one endpoint gap divided by one less than
the size of the full window, as in Olshanski (25). -/
theorem integral_tail_erase_sub (s : Finset ι) (b : ι → ℝ)
    (hb : Set.InjOn b s) (hs : 3 ≤ s.card) {a c : ι} (ha : a ∈ s) (hc : c ∈ s) (y : ℝ) :
    (∫ x in Ioi y, explicitSpline (s.erase c) b x) -
        (∫ x in Ioi y, explicitSpline (s.erase a) b x) =
      (b a - b c) / ((s.card-1 : ℕ) : ℝ) * explicitSpline s b y := by
  have hca : 2 ≤ (s.erase a).card := by rw [card_erase_of_mem ha]; omega
  have hcc : 2 ≤ (s.erase c).card := by rw [card_erase_of_mem hc]; omega
  rw [integral_tail_explicitSpline _ _ hcc, integral_tail_explicitSpline _ _ hca,
    card_erase_of_mem ha, card_erase_of_mem hc]
  have he : s.card - 1 - 1 = s.card-2 := by omega
  rw [he, sum_erase_splineDenominator s b hb hc, sum_erase_splineDenominator s b hb ha,
    ← Finset.sum_sub_distrib, explicitSpline]
  have hne : ((s.card-1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, div_mul_cancel₀ _ hne, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The total mass of the fundamental spline with distinct knots is one.
Nonnegativity and identification with an orbital corner are separate. -/
theorem integral_explicitSpline_eq_one (s : Finset ι) (b : ι → ℝ)
    (hb : Set.InjOn b s) (hs : 2 ≤ s.card) :
    (∫ x, explicitSpline s b x) = 1 := by
  obtain ⟨i₀, _, hmin⟩ := s.exists_min_image b (Finset.card_pos.mp (by omega))
  let y := b i₀ - 1
  have hy (i : ι) (hi : i ∈ s) : y < b i :=
    (sub_lt_self _ zero_lt_one).trans_le (hmin i hi)
  have ht := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure ℝ))
    (f := explicitSpline s b) (s := Ioi y) (fun x hx =>
      explicitSpline_eq_zero_of_lt_knots s b hb hs (fun i hi => (le_of_not_gt hx).trans_lt (hy i hi)))
  rw [← ht, integral_tail_explicitSpline s b hs]
  let Q : Polynomial ℝ := (Polynomial.X - Polynomial.C y)^(s.card-1)
  have hQ : Q.degree = ((s.card-1 : ℕ) : WithBot ℕ) := by
    simp only [Q, Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_one]
  have hdeg : Q.degree < s.card := by rw [hQ]; exact_mod_cast (show s.card-1 < s.card by omega)
  have hmonic : Q.Monic := (Polynomial.monic_X_sub_C y).pow _
  have hc : Q.coeff (s.card-1) = 1 := by
    have hd : Q.natDegree = s.card-1 := Polynomial.natDegree_eq_of_degree_eq_some hQ
    rw [← hd, Polynomial.coeff_natDegree, hmonic.leadingCoeff]
  have he := Lagrange.coeff_eq_sum hb hdeg
  rw [hc] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Q, truncatedPower, ite_eq_left (hy i hi), Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, splineDenominator]

end ISDE.Approximation
